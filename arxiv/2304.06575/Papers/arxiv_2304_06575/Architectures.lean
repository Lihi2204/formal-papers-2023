module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Badger, "Adversarial Examples
   from Dimensional Invariance", arXiv:2304.06575 (v1), https://arxiv.org/abs/2304.06575v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2304_06575.EffectiveBijectivity
public import Papers.arxiv_2304_06575.ExpansionRatio
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2304_06575.DimensionalInvariance
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Neural Network Architectures, Bottlenecks, and Expansion Ratios

This module formalizes Sections 1, 2, 4, 5, and the Appendix of Benjamin L. Badger,
*Adversarial Examples from Dimensional Invariance* (`arXiv:2304.06575v1`), connecting
dimensional invariance (`DimensionalInvariance`), finite-dataset effective injectivity
(`EffectiveBijectivity`), and the neighborhood expansion ratio (`ExpansionRatio`) to concrete
multilayer perceptron specifications (`TauCeti.Neuromanifold.MLPSpec ℝ L`).

## Main declarations

* `continuous_evalPrefix_of_continuous`, `continuous_realize_of_continuous`,
  `continuous_realizeWeights_of_continuous`, `continuous_relu_activation`,
  `continuous_realize_relu`: continuity of real MLP prefixes and realizations whenever hidden
  activations are continuous (including ReLU and bias-free networks).
* `contDiff_evalPrefix`, `contDiff_realize`, `contDiff_evalPrefix_of_contDiff`,
  `contDiff_realize_of_contDiff`, `contDiff_realizeWeights_of_contDiff`,
  `contDiff_evalPrefix_tanh`, `contDiff_realize_tanh`: `C^n` regularity and real-analyticity
  (`ContDiff ℝ ⊤`, i.e., `n = ω`) of real MLP realizations, specialized to `Real.tanh`.
* `mlp_not_bijective_of_width_ne`, `mlp_not_injOn_of_width_gt`: no continuous MLP with
  mismatched input/output dimensions can realize a bijection, and when output dimension is
  strictly smaller than input dimension it cannot be injective on any nonempty open set.
* `not_injOn_comp_of_continuousOn_of_gt`, `not_bijective_comp_of_continuous_of_gt`,
  `evalFrom`, `encoderRealize`, `decoderRealize`,
  `realize_eq_decoderRealize_comp_encoderRealize`, `mlp_not_injOn_of_bottleneck`,
  `mlp_not_bijective_of_bottleneck`: explicit prefix-suffix factorization at an intermediate
  layer and the obstruction to local injectivity and global bijectivity for any bottlenecked
  autoencoder.
* `funneled16xWidths`, `funneled16xSpec`, `funneled8xWidths`, `funneled8xSpec`,
  `funneledWithIOWidths`, `funneled16xHiddenWithIOSpec`, `funneled8xHiddenWithIOSpec`,
  `ganGeneratorSpec`, `ganDiscriminatorSpec`, `ganGenerator_tanh_not_bijective_witness`,
  `ganDiscriminator_tanh_not_bijective_witness`: exact Appendix 16x/8x funneled autoencoder
  (both full-layer and hidden-layer-with-IO conventions) and Section 5 GAN
  generator/discriminator specifications and impossibility theorems.
* `leakyRelu`, `continuous_leakyRelu`, `bijective_leakyRelu`, `overcompleteSpec`,
  `overcompleteParams`, `overcompleteParams_realize`, `overcompleteParams_ne_id`,
  `overcomplete242_realize`, `overcomplete242_bijective_ne_id`: non-identity continuous bijective
  overcomplete autoencoder contrast.
* `contDiff_mlp_expansionRatio_tendsto`, `tanh_mlp_expansionRatio_tendsto`,
  `witnessMLP_effectively_injective_and_not_bijective`, `witnessMLP_not_injOn_open`,
  `tanhBridgeParams_expansionRatio_tendsto`: bridges linking smooth `MLPSpec` realizations to
  `ExpansionRatio` non-divergence and `EffectiveBijectivity`'s `witnessMLP`.

## Source correspondence

* Sections 1, 2, and 4 (`arXiv:2304.06575v1`): `continuous_realize_of_continuous`,
  `contDiff_realize_of_contDiff`, `contDiff_realize_tanh`, `continuous_relu_activation`.
* Sections 2 and 3: `mlp_not_bijective_of_width_ne`, `mlp_not_injOn_of_width_gt`.
* Section 4, lines 158 and 197, and Figure S1: `not_injOn_comp_of_continuousOn_of_gt`,
  `not_bijective_comp_of_continuous_of_gt`, `encoderRealize`, `decoderRealize`,
  `mlp_not_injOn_of_bottleneck`, `mlp_not_bijective_of_bottleneck`, `leakyRelu`,
  `overcompleteSpec`, `overcompleteParams`, `overcomplete242_bijective_ne_id`.
* Section 5, lines 203 and 214: `ganGeneratorSpec`, `ganDiscriminatorSpec`.
* Appendix, lines 226–233: `funneled16xWidths`, `funneled16xSpec`, `funneled8xWidths`,
  `funneled8xSpec`, `funneled16xHiddenWithIOSpec`, `funneled8xHiddenWithIOSpec`.

## Formalization Notes

Appendix A (`template.tex:226–232`) refers to `[2000, 1000, 500, 250, 166, 125, 166, 250, 500,
1000, 2000]` (16x) and `[2000, 1000, 500, 250, 500, 1000, 2000]` (8x) as "hidden layer widths",
consistent both with full layer lists (since `2000 / 125 = 16` and `2000 / 250 = 8`) and with
hidden layer lists flanked by external `n`-dimensional input/output layers. Both conventions are
formalized (`funneled16xSpec` / `funneled8xSpec` and `funneled16xHiddenWithIOSpec` /
`funneled8xHiddenWithIOSpec`), yielding identical bottleneck obstructions whenever `125 < n`
(resp. `250 < n`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2304_06575

open TauCeti.Neuromanifold

/-! ### Continuity and Smoothness of Real MLPs -/

section Regularity

/-- If every hidden activation of `A : MLPSpec ℝ L` is continuous, then every layer activation
`A.layerActivation i` (including the identity output activation) is continuous. -/
theorem continuous_layerActivation_of_continuous {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j)) (i : Fin L) :
    Continuous (A.layerActivation i) := by
  by_cases hi : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hi]
    exact hσ ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    exact continuous_id

/-- If every hidden activation of `A : MLPSpec ℝ L` is continuous, then for every parameter
vector `θ : A.Parameters` and layer index `i`, the prefix map `x ↦ A.evalPrefix θ x i` is
continuous. -/
theorem continuous_evalPrefix_of_continuous {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) (i : Fin (L + 1)) :
    Continuous (fun x ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    rw [show (fun x ↦ A.evalPrefix θ x 0) = id from funext (A.evalPrefix_zero θ)]
    exact continuous_id
  | succ i ih =>
    simp_rw [MLPSpec.evalPrefix_succ]
    refine continuous_pi fun j ↦ ?_
    refine (continuous_layerActivation_of_continuous A hσ i).comp ?_
    refine Continuous.add ?_ continuous_const
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((continuous_apply k).comp ih)

/-- If every hidden activation of `A : MLPSpec ℝ L` is continuous, then `A.realize θ` is
continuous for every parameter vector `θ : A.Parameters`. -/
theorem continuous_realize_of_continuous {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    Continuous (A.realize θ) := by
  rw [show A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) from funext (A.realize_def θ)]
  exact continuous_evalPrefix_of_continuous A hσ θ (Fin.last L)

/-- If every hidden activation of `A : MLPSpec ℝ L` is `C^n` (for any order
`n : WithTop ℕ∞`), then every layer activation `A.layerActivation i` is `C^n`. -/
theorem contDiff_layerActivation {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (hσ : ∀ j, ContDiff ℝ n (A.activation j)) (i : Fin L) :
    ContDiff ℝ n (A.layerActivation i) := by
  by_cases hi : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hi]
    exact hσ ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    exact contDiff_id

/-- If every hidden activation of `A : MLPSpec ℝ L` is `C^n`, then for every parameter vector
`θ : A.Parameters` and layer index `i`, the prefix map `x ↦ A.evalPrefix θ x i` is `C^n`. -/
theorem contDiff_evalPrefix {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (hσ : ∀ j, ContDiff ℝ n (A.activation j)) (θ : A.Parameters) (i : Fin (L + 1)) :
    ContDiff ℝ n (fun x ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    rw [show (fun x ↦ A.evalPrefix θ x 0) = id from funext (A.evalPrefix_zero θ)]
    exact contDiff_id
  | succ i ih =>
    simp_rw [MLPSpec.evalPrefix_succ]
    refine contDiff_pi' fun j ↦ ?_
    refine (contDiff_layerActivation A hσ i).comp ?_
    refine ContDiff.add ?_ contDiff_const
    simp only [Matrix.mulVec, dotProduct, ← smul_eq_mul]
    exact ContDiff.sum fun k _ ↦ ((contDiff_apply ℝ (fun _ ↦ ℝ) k).comp ih).const_smul _

/-- If every hidden activation of `A : MLPSpec ℝ L` is `C^n`, then `A.realize θ` is `C^n` for
every parameter vector `θ : A.Parameters`. -/
theorem contDiff_realize {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (hσ : ∀ j, ContDiff ℝ n (A.activation j)) (θ : A.Parameters) :
    ContDiff ℝ n (A.realize θ) := by
  rw [show A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) from funext (A.realize_def θ)]
  exact contDiff_evalPrefix A hσ θ (Fin.last L)

/-- If every hidden activation of `A : MLPSpec ℝ L` is real-analytic (`ContDiff ℝ ⊤`, i.e.,
`n = ω = ⊤`, hence `C^∞` smooth), then every prefix map `x ↦ A.evalPrefix θ x i` is
real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_evalPrefix_of_contDiff {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, ContDiff ℝ ⊤ (A.activation j)) (θ : A.Parameters) (i : Fin (L + 1)) :
    ContDiff ℝ ⊤ (fun x ↦ A.evalPrefix θ x i) :=
  contDiff_evalPrefix A hσ θ i

/-- If every hidden activation of `A : MLPSpec ℝ L` is real-analytic (`ContDiff ℝ ⊤`, i.e.,
`n = ω = ⊤`, hence `C^∞` smooth), then `A.realize θ` is real-analytic (`ContDiff ℝ ⊤`) for
every parameter vector `θ : A.Parameters`. -/
theorem contDiff_realize_of_contDiff {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, ContDiff ℝ ⊤ (A.activation j)) (θ : A.Parameters) :
    ContDiff ℝ ⊤ (A.realize θ) :=
  contDiff_realize A hσ θ

/-- Any `MLPSpec ℝ L` with `Real.tanh` hidden activations has `C^n` regularity for every order
`n : WithTop ℕ∞` (in particular smooth for `n = ∞` and real-analytic for `n = ω = ⊤`) on all
prefix evaluations, for every `θ : A.Parameters`. -/
theorem contDiff_evalPrefix_tanh {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (htanh : ∀ j, A.activation j = Real.tanh) (θ : A.Parameters) (i : Fin (L + 1)) :
    ContDiff ℝ n (fun x ↦ A.evalPrefix θ x i) :=
  contDiff_evalPrefix A (fun j ↦ by rw [htanh j]; exact Real.contDiff_tanh) θ i

/-- Any `MLPSpec ℝ L` with `Real.tanh` hidden activations has `C^n` regularity for every order
`n : WithTop ℕ∞` (in particular smooth for `n = ∞` and real-analytic for `n = ω = ⊤`) on its
realization `A.realize θ`, for every `θ : A.Parameters`. -/
theorem contDiff_realize_tanh {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (htanh : ∀ j, A.activation j = Real.tanh) (θ : A.Parameters) :
    ContDiff ℝ n (A.realize θ) := by
  rw [show A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) from funext (A.realize_def θ)]
  exact contDiff_evalPrefix_tanh A htanh θ (Fin.last L)

/-- Any `MLPSpec ℝ L` with `Real.tanh` hidden activations has continuous realization
`A.realize θ`. -/
theorem continuous_realize_tanh {L : ℕ} (A : MLPSpec ℝ L)
    (htanh : ∀ j, A.activation j = Real.tanh) (θ : A.Parameters) :
    Continuous (A.realize θ) :=
  continuous_realize_of_continuous A (fun j ↦ by rw [htanh j]; exact Real.continuous_tanh) θ

/-- The scalar ReLU activation `t ↦ max 0 t` is continuous on `ℝ`. -/
theorem continuous_relu_activation : Continuous (fun t : ℝ ↦ max 0 t) :=
  continuous_const.max continuous_id

/-- Any `MLPSpec ℝ L` with ReLU hidden activations has continuous realization `A.realize θ`. -/
theorem continuous_realize_relu {L : ℕ} (A : MLPSpec ℝ L)
    (hrelu : ∀ j, A.activation j = fun t : ℝ ↦ max 0 t) (θ : A.Parameters) :
    Continuous (A.realize θ) :=
  continuous_realize_of_continuous A
    (fun j ↦ by rw [hrelu j]; exact continuous_relu_activation) θ

/-- If every hidden activation of `A : MLPSpec ℝ L` is continuous, then the bias-free
realization `A.realizeWeights w` is continuous for every `w : A.Weights`. -/
theorem continuous_realizeWeights_of_continuous {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j)) (w : A.Weights) :
    Continuous (A.realizeWeights w) := by
  rw [A.realizeWeights_def]
  exact continuous_realize_of_continuous A hσ (A.zeroBias w)

/-- If every hidden activation of `A : MLPSpec ℝ L` is real-analytic (`ContDiff ℝ ⊤`, i.e.,
`n = ω = ⊤`, hence `C^∞` smooth), then the bias-free realization `A.realizeWeights w` is
real-analytic (`ContDiff ℝ ⊤`) for every `w : A.Weights`. -/
theorem contDiff_realizeWeights_of_contDiff {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, ContDiff ℝ ⊤ (A.activation j)) (w : A.Weights) :
    ContDiff ℝ ⊤ (A.realizeWeights w) := by
  rw [A.realizeWeights_def]
  exact contDiff_realize_of_contDiff A hσ (A.zeroBias w)

end Regularity

/-! ### Classifiers and Generative Models with Mismatched Endpoint Widths -/

section EndpointMismatch

/-- No continuous MLP specification whose input width differs from its output width can ever
realize a bijection, for any parameter choice `θ : A.Parameters`. -/
theorem mlp_not_bijective_of_width_ne {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j))
    (hne : A.width 0 ≠ A.width (Fin.last L)) (θ : A.Parameters) :
    ¬ Function.Bijective (A.realize θ) := by
  intro hbij
  exact bijective_not_continuous_of_ne hne (A.realize θ) hbij
    (continuous_realize_of_continuous A hσ θ)

/-- No continuous MLP specification whose output width is strictly smaller than its input width
can be injective on any nonempty open subset `U` of the input space. -/
theorem mlp_not_injOn_of_width_gt {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j))
    (hgt : A.width (Fin.last L) < A.width 0) (θ : A.Parameters)
    {U : Set (Fin (A.width 0) → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ Set.InjOn (A.realize θ) U := by
  intro hinj
  exact not_continuousOn_of_injOn_of_gt hgt hU_open hU_ne hinj
    (continuous_realize_of_continuous A hσ θ).continuousOn

end EndpointMismatch

/-! ### Bottlenecked and Funneled Autoencoders -/

section Bottlenecks

/-- General composition obstruction: if `h : ℝⁿ → ℝᵏ` with `k < n` is continuous on a
nonempty open set `U`, then no composite `g ∘ h : ℝⁿ → ℝᵐ` (even with discontinuous `g`) can
be injective on `U`. -/
theorem not_injOn_comp_of_continuousOn_of_gt {n k m : ℕ} (hkn : k < n)
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {h : (Fin n → ℝ) → (Fin k → ℝ)} (hh_cont : ContinuousOn h U)
    (g : (Fin k → ℝ) → (Fin m → ℝ)) :
    ¬ Set.InjOn (g ∘ h) U := by
  intro hinj
  have hh_inj : Set.InjOn h U := fun x hx y hy hxy ↦ hinj hx hy (congrArg g hxy)
  exact not_continuousOn_of_injOn_of_gt hkn hU_open hU_ne hh_inj hh_cont

/-- Global bijection corollary of `not_injOn_comp_of_continuousOn_of_gt`: if `h : ℝⁿ → ℝᵏ` is
continuous everywhere and `k < n`, then no composite `g ∘ h : ℝⁿ → ℝᵐ` is bijective. -/
theorem not_bijective_comp_of_continuous_of_gt {n k m : ℕ} (hkn : k < n)
    {h : (Fin n → ℝ) → (Fin k → ℝ)} (hh_cont : Continuous h)
    (g : (Fin k → ℝ) → (Fin m → ℝ)) :
    ¬ Function.Bijective (g ∘ h) := by
  intro hbij
  exact not_injOn_comp_of_continuousOn_of_gt hkn isOpen_univ Set.univ_nonempty
    hh_cont.continuousOn g hbij.injective.injOn

/-- Suffix layer evaluation of an MLP specification `A` starting from a state `v` at
intermediate layer `k : Fin (L + 1)`. At layer `k` it injects `v`, and above layer `k` it
advances using the layers of `A`. -/
@[expose] def evalFrom {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (θ : A.Parameters) (k : Fin (L + 1)) (v : Fin (A.width k) → K) :
    (i : Fin (L + 1)) → Fin (A.width i) → K :=
  Fin.induction
    (if hk : (0 : Fin (L + 1)) = k then
      fun j ↦ v (Fin.cast (congrArg A.width hk) j)
     else 0)
    (fun i prev ↦
      if hk : i.succ = k then
        fun j ↦ v (Fin.cast (congrArg A.width hk) j)
      else
        fun j ↦ A.layerActivation i (Matrix.mulVec (θ i).1 prev j + (θ i).2 j))

/-- Definitional unfolding of `evalFrom`. -/
theorem evalFrom_def {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (θ : A.Parameters) (k : Fin (L + 1)) (v : Fin (A.width k) → K) :
    evalFrom A θ k v = Fin.induction
      (if hk : (0 : Fin (L + 1)) = k then
        fun j ↦ v (Fin.cast (congrArg A.width hk) j)
       else 0)
      (fun i prev ↦
        if hk : i.succ = k then
          fun j ↦ v (Fin.cast (congrArg A.width hk) j)
        else
          fun j ↦ A.layerActivation i (Matrix.mulVec (θ i).1 prev j + (θ i).2 j)) :=
  rfl

/-- Base-case evaluation of `evalFrom` at layer `0`. -/
theorem evalFrom_zero {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (θ : A.Parameters) (k : Fin (L + 1)) (v : Fin (A.width k) → K) :
    evalFrom A θ k v 0 =
      if hk : (0 : Fin (L + 1)) = k then
        fun j ↦ v (Fin.cast (congrArg A.width hk) j)
      else 0 :=
  Fin.induction_zero ..

/-- Inductive-step evaluation of `evalFrom` at layer `i.succ`. -/
theorem evalFrom_succ {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (θ : A.Parameters) (k : Fin (L + 1)) (v : Fin (A.width k) → K) (i : Fin L) :
    evalFrom A θ k v i.succ =
      if hk : i.succ = k then
        fun j ↦ v (Fin.cast (congrArg A.width hk) j)
      else
        fun j ↦ A.layerActivation i
          (Matrix.mulVec (θ i).1 (evalFrom A θ k v i.castSucc) j + (θ i).2 j) :=
  Fin.induction_succ ..

/-- Evaluating `evalFrom` at its own starting layer `k` returns `v`. -/
@[simp]
theorem evalFrom_self {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (θ : A.Parameters) (k : Fin (L + 1)) (v : Fin (A.width k) → K) :
    evalFrom A θ k v k = v := by
  cases k using Fin.cases with
  | zero =>
    rw [evalFrom_zero]
    split_ifs with hk
    · rfl
    · exact absurd rfl hk
  | succ i =>
    rw [evalFrom_succ]
    split_ifs with hk
    · rfl
    · exact absurd rfl hk

/-- Above the starting layer `k`, `evalFrom` advances by the affine layer and activation of
`A`. -/
theorem evalFrom_succ_of_ne {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (θ : A.Parameters) (k : Fin (L + 1)) (v : Fin (A.width k) → K) {i : Fin L}
    (hik : i.succ ≠ k) :
    evalFrom A θ k v i.succ = fun j ↦
      A.layerActivation i (Matrix.mulVec (θ i).1 (evalFrom A θ k v i.castSucc) j + (θ i).2 j) := by
  rw [evalFrom_succ]
  split_ifs with hk
  · exact absurd hk hik
  · rfl

/-- From intermediate layer `k` onward (`k ≤ i`), `A.evalPrefix θ x i` agrees with `evalFrom`
starting from `A.evalPrefix θ x k`. -/
theorem evalPrefix_eq_evalFrom {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ}
    (A : MLPSpec K L) (θ : A.Parameters) (x : Fin (A.width 0) → K)
    {k i : Fin (L + 1)} (hki : k ≤ i) :
    A.evalPrefix θ x i = evalFrom A θ k (A.evalPrefix θ x k) i := by
  induction i using Fin.induction with
  | zero =>
    have hk0 : k = 0 := Fin.le_zero_iff.mp hki
    subst hk0
    exact (evalFrom_self A θ 0 _).symm
  | succ i ih =>
    rcases lt_or_eq_of_le hki with hlt | rfl
    · have hle : k ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hne : i.succ ≠ k := hlt.ne'
      rw [MLPSpec.evalPrefix_succ, evalFrom_succ_of_ne A θ k _ hne, ih hle]
    · exact (evalFrom_self A θ _ _).symm

/-- If every hidden activation of `A : MLPSpec ℝ L` is continuous, then `v ↦ evalFrom A θ k v i`
is continuous for every layer `i : Fin (L + 1)`. -/
theorem continuous_evalFrom_of_continuous {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) (k i : Fin (L + 1)) :
    Continuous (fun v ↦ evalFrom A θ k v i) := by
  induction i using Fin.induction with
  | zero =>
    by_cases hk : (0 : Fin (L + 1)) = k
    · have heq : (fun v ↦ evalFrom A θ k v 0) =
          fun v j ↦ v (Fin.cast (congrArg A.width hk) j) := by
        funext v
        rw [evalFrom_zero]
        split_ifs
        rfl
      rw [heq]
      exact continuous_pi fun j ↦ continuous_apply _
    · have heq : (fun v ↦ evalFrom A θ k v 0) = 0 := by
        funext v
        rw [evalFrom_zero]
        split_ifs
        rfl
      rw [heq]
      exact continuous_const
  | succ i ih =>
    by_cases hk : i.succ = k
    · have heq : (fun v ↦ evalFrom A θ k v i.succ) =
          fun v j ↦ v (Fin.cast (congrArg A.width hk) j) := by
        funext v
        rw [evalFrom_succ]
        split_ifs
        rfl
      rw [heq]
      exact continuous_pi fun j ↦ continuous_apply _
    · have heq : (fun v ↦ evalFrom A θ k v i.succ) =
          fun v j ↦ A.layerActivation i
            (Matrix.mulVec (θ i).1 (evalFrom A θ k v i.castSucc) j + (θ i).2 j) := by
        funext v
        exact evalFrom_succ_of_ne A θ k v hk
      rw [heq]
      refine continuous_pi fun j ↦ ?_
      refine (continuous_layerActivation_of_continuous A hσ i).comp ?_
      refine Continuous.add ?_ continuous_const
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun m _ ↦ continuous_const.mul ((continuous_apply m).comp ih)

/-- If every hidden activation of `A : MLPSpec ℝ L` is `C^n`, then `v ↦ evalFrom A θ k v i`
is `C^n` for every layer `i : Fin (L + 1)`. -/
theorem contDiff_evalFrom {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (hσ : ∀ j, ContDiff ℝ n (A.activation j)) (θ : A.Parameters) (k i : Fin (L + 1)) :
    ContDiff ℝ n (fun v ↦ evalFrom A θ k v i) := by
  induction i using Fin.induction with
  | zero =>
    by_cases hk : (0 : Fin (L + 1)) = k
    · have heq : (fun v ↦ evalFrom A θ k v 0) =
          fun v j ↦ v (Fin.cast (congrArg A.width hk) j) := by
        funext v
        rw [evalFrom_zero]
        split_ifs
        rfl
      rw [heq]
      exact contDiff_pi' fun j ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _
    · have heq : (fun v ↦ evalFrom A θ k v 0) = 0 := by
        funext v
        rw [evalFrom_zero]
        split_ifs
        rfl
      rw [heq]
      exact contDiff_const
  | succ i ih =>
    by_cases hk : i.succ = k
    · have heq : (fun v ↦ evalFrom A θ k v i.succ) =
          fun v j ↦ v (Fin.cast (congrArg A.width hk) j) := by
        funext v
        rw [evalFrom_succ]
        split_ifs
        rfl
      rw [heq]
      exact contDiff_pi' fun j ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _
    · have heq : (fun v ↦ evalFrom A θ k v i.succ) =
          fun v j ↦ A.layerActivation i
            (Matrix.mulVec (θ i).1 (evalFrom A θ k v i.castSucc) j + (θ i).2 j) := by
        funext v
        exact evalFrom_succ_of_ne A θ k v hk
      rw [heq]
      refine contDiff_pi' fun j ↦ ?_
      refine (contDiff_layerActivation A hσ i).comp ?_
      refine ContDiff.add ?_ contDiff_const
      simp only [Matrix.mulVec, dotProduct, ← smul_eq_mul]
      exact ContDiff.sum fun m _ ↦ ((contDiff_apply ℝ (fun _ ↦ ℝ) m).comp ih).const_smul _

/-- Prefix encoder map of `A` from the input layer `0` to intermediate layer `k`. -/
@[expose] def encoderRealize {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (k : Fin (L + 1)) (θ : A.Parameters) (x : Fin (A.width 0) → K) :
    Fin (A.width k) → K :=
  A.evalPrefix θ x k

/-- Definitional unfolding of `encoderRealize`. -/
theorem encoderRealize_def {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (k : Fin (L + 1)) (θ : A.Parameters) (x : Fin (A.width 0) → K) :
    encoderRealize A k θ x = A.evalPrefix θ x k :=
  rfl

/-- Pointwise evaluation of `encoderRealize`. -/
@[simp, grind =]
theorem encoderRealize_apply {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (k : Fin (L + 1)) (θ : A.Parameters) (x : Fin (A.width 0) → K) (j : Fin (A.width k)) :
    encoderRealize A k θ x j = A.evalPrefix θ x k j :=
  rfl

/-- Suffix decoder map of `A` from intermediate layer `k` to the output layer `Fin.last L`. -/
@[expose] def decoderRealize {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (k : Fin (L + 1)) (θ : A.Parameters) (v : Fin (A.width k) → K) :
    Fin (A.width (Fin.last L)) → K :=
  evalFrom A θ k v (Fin.last L)

/-- Definitional unfolding of `decoderRealize`. -/
theorem decoderRealize_def {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (k : Fin (L + 1)) (θ : A.Parameters) (v : Fin (A.width k) → K) :
    decoderRealize A k θ v = evalFrom A θ k v (Fin.last L) :=
  rfl

/-- Pointwise evaluation of `decoderRealize`. -/
@[simp, grind =]
theorem decoderRealize_apply {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ} (A : MLPSpec K L)
    (k : Fin (L + 1)) (θ : A.Parameters) (v : Fin (A.width k) → K)
    (j : Fin (A.width (Fin.last L))) :
    decoderRealize A k θ v j = evalFrom A θ k v (Fin.last L) j :=
  rfl

/-- Factorization of any MLP realization through its prefix encoder and suffix decoder at any
intermediate layer `k : Fin (L + 1)`. -/
theorem realize_eq_decoderRealize_comp_encoderRealize {K : Type*} [NonUnitalNonAssocSemiring K]
    {L : ℕ} (A : MLPSpec K L) (k : Fin (L + 1)) (θ : A.Parameters) :
    A.realize θ = decoderRealize A k θ ∘ encoderRealize A k θ := by
  funext x
  exact (A.realize_def θ x).trans (evalPrefix_eq_evalFrom A θ x (Fin.le_last k))

/-- Continuity of the prefix encoder map `encoderRealize A k θ` when hidden activations are
continuous. -/
theorem continuous_encoderRealize {L : ℕ} (A : MLPSpec ℝ L) (k : Fin (L + 1))
    (hσ : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    Continuous (encoderRealize A k θ) :=
  continuous_evalPrefix_of_continuous A hσ θ k

/-- Continuity of the suffix decoder map `decoderRealize A k θ` when hidden activations are
continuous. -/
theorem continuous_decoderRealize {L : ℕ} (A : MLPSpec ℝ L) (k : Fin (L + 1))
    (hσ : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    Continuous (decoderRealize A k θ) :=
  continuous_evalFrom_of_continuous A hσ θ k (Fin.last L)

/-- `C^n` regularity of `encoderRealize A k θ` when hidden activations are `C^n`. -/
theorem contDiff_encoderRealize {L : ℕ} (A : MLPSpec ℝ L) (k : Fin (L + 1))
    {n : WithTop ℕ∞} (hσ : ∀ j, ContDiff ℝ n (A.activation j)) (θ : A.Parameters) :
    ContDiff ℝ n (encoderRealize A k θ) :=
  contDiff_evalPrefix A hσ θ k

/-- `C^n` regularity of `decoderRealize A k θ` when hidden activations are `C^n`. -/
theorem contDiff_decoderRealize {L : ℕ} (A : MLPSpec ℝ L) (k : Fin (L + 1))
    {n : WithTop ℕ∞} (hσ : ∀ j, ContDiff ℝ n (A.activation j)) (θ : A.Parameters) :
    ContDiff ℝ n (decoderRealize A k θ) :=
  contDiff_evalFrom A hσ θ k (Fin.last L)

/-- **Bottleneck local-injectivity obstruction**: if a continuous MLP specification has an
intermediate bottleneck layer `k` with `A.width k < A.width 0`, then `A.realize θ` cannot be
injective on any nonempty open set `U` (even when `A.width 0 = A.width (Fin.last L)`). -/
theorem mlp_not_injOn_of_bottleneck {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j)) (k : Fin (L + 1))
    (hk : A.width k < A.width 0) (θ : A.Parameters)
    {U : Set (Fin (A.width 0) → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ Set.InjOn (A.realize θ) U := by
  rw [realize_eq_decoderRealize_comp_encoderRealize A k θ]
  exact not_injOn_comp_of_continuousOn_of_gt hk hU_open hU_ne
    (continuous_encoderRealize A k hσ θ).continuousOn (decoderRealize A k θ)

/-- **Bottleneck global-bijectivity obstruction**: if a continuous MLP specification has an
intermediate bottleneck layer `k` with `A.width k < A.width 0`, then `A.realize θ` can never
realize a bijection (even when `A.width 0 = A.width (Fin.last L)`). -/
theorem mlp_not_bijective_of_bottleneck {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j)) (k : Fin (L + 1))
    (hk : A.width k < A.width 0) (θ : A.Parameters) :
    ¬ Function.Bijective (A.realize θ) := by
  rw [realize_eq_decoderRealize_comp_encoderRealize A k θ]
  exact not_bijective_comp_of_continuous_of_gt hk
    (continuous_encoderRealize A k hσ θ) (decoderRealize A k θ)

end Bottlenecks

/-! ### Paper and Appendix Architecture Specifications -/

section ConcreteArchitectures

/-- Layer widths of the 16x funneled autoencoder:
`[2000, 1000, 500, 250, 166, 125, 166, 250, 500, 1000, 2000]`. -/
@[expose] def funneled16xWidths : Fin 11 → ℕ :=
  ![2000, 1000, 500, 250, 166, 125, 166, 250, 500, 1000, 2000]

/-- Definitional unfolding of `funneled16xWidths`. -/
theorem funneled16xWidths_def :
    funneled16xWidths = ![2000, 1000, 500, 250, 166, 125, 166, 250, 500, 1000, 2000] :=
  rfl

/-- Depth-10 MLP specification for the 16x funneled autoencoder with hidden activations `σ`. -/
@[expose] def funneled16xSpec (σ : Fin 9 → ℝ → ℝ) : MLPSpec ℝ 10 where
  width := funneled16xWidths
  activation := σ

/-- Definitional unfolding of `funneled16xSpec`. -/
theorem funneled16xSpec_def (σ : Fin 9 → ℝ → ℝ) :
    funneled16xSpec σ = ⟨funneled16xWidths, σ⟩ :=
  rfl

/-- Widths of `funneled16xSpec σ` equal `funneled16xWidths`. -/
@[simp]
theorem funneled16xSpec_width (σ : Fin 9 → ℝ → ℝ) :
    (funneled16xSpec σ).width = funneled16xWidths :=
  rfl

/-- Hidden activations of `funneled16xSpec σ` equal `σ`. -/
@[simp]
theorem funneled16xSpec_activation (σ : Fin 9 → ℝ → ℝ) :
    (funneled16xSpec σ).activation = σ :=
  rfl

/-- The 16x funneled autoencoder has matching input and output dimension `2000`. -/
theorem funneled16x_autoencoder_dim (σ : Fin 9 → ℝ → ℝ) :
    (funneled16xSpec σ).width 0 = 2000 ∧ (funneled16xSpec σ).width (Fin.last 10) = 2000 :=
  ⟨rfl, rfl⟩

/-- Layer `5` of the 16x funneled autoencoder has width `125`, yielding compression factor
`2000 / 125 = 16` and strict bottleneck `width 5 < width 0`. -/
theorem funneled16x_bottleneck (σ : Fin 9 → ℝ → ℝ) :
    (funneled16xSpec σ).width 5 = 125 ∧ 2000 / 125 = 16 ∧
      (funneled16xSpec σ).width 5 < (funneled16xSpec σ).width 0 := by
  refine ⟨rfl, by norm_num, ?_⟩
  change (125 : ℕ) < 2000
  decide

/-- No continuous 16x funneled autoencoder can realize a bijection `ℝ²⁰⁰⁰ → ℝ²⁰⁰⁰`. -/
theorem funneled16x_not_bijective (σ : Fin 9 → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (funneled16xSpec σ).Parameters) :
    ¬ Function.Bijective ((funneled16xSpec σ).realize θ) :=
  mlp_not_bijective_of_bottleneck (funneled16xSpec σ) hσ 5
    (funneled16x_bottleneck σ).2.2 θ

/-- Concrete `Real.tanh` specialization of `funneled16x_not_bijective`. -/
theorem funneled16x_tanh_not_bijective
    (θ : (funneled16xSpec (fun _ ↦ Real.tanh)).Parameters) :
    ¬ Function.Bijective ((funneled16xSpec (fun _ ↦ Real.tanh)).realize θ) :=
  funneled16x_not_bijective (fun _ ↦ Real.tanh) (fun _ ↦ Real.continuous_tanh) θ

/-- No continuous 16x funneled autoencoder can be injective on any nonempty open subset of
`ℝ²⁰⁰⁰`. -/
theorem funneled16x_not_injOn_open (σ : Fin 9 → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (funneled16xSpec σ).Parameters) {U : Set (Fin 2000 → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ Set.InjOn ((funneled16xSpec σ).realize θ) U :=
  mlp_not_injOn_of_bottleneck (funneled16xSpec σ) hσ 5
    (funneled16x_bottleneck σ).2.2 θ hU_open hU_ne

/-- Layer widths of the 8x funneled autoencoder:
`[2000, 1000, 500, 250, 500, 1000, 2000]`. -/
@[expose] def funneled8xWidths : Fin 7 → ℕ :=
  ![2000, 1000, 500, 250, 500, 1000, 2000]

/-- Definitional unfolding of `funneled8xWidths`. -/
theorem funneled8xWidths_def :
    funneled8xWidths = ![2000, 1000, 500, 250, 500, 1000, 2000] :=
  rfl

/-- Depth-6 MLP specification for the 8x funneled autoencoder with hidden activations `σ`. -/
@[expose] def funneled8xSpec (σ : Fin 5 → ℝ → ℝ) : MLPSpec ℝ 6 where
  width := funneled8xWidths
  activation := σ

/-- Definitional unfolding of `funneled8xSpec`. -/
theorem funneled8xSpec_def (σ : Fin 5 → ℝ → ℝ) :
    funneled8xSpec σ = ⟨funneled8xWidths, σ⟩ :=
  rfl

/-- Widths of `funneled8xSpec σ` equal `funneled8xWidths`. -/
@[simp]
theorem funneled8xSpec_width (σ : Fin 5 → ℝ → ℝ) :
    (funneled8xSpec σ).width = funneled8xWidths :=
  rfl

/-- Hidden activations of `funneled8xSpec σ` equal `σ`. -/
@[simp]
theorem funneled8xSpec_activation (σ : Fin 5 → ℝ → ℝ) :
    (funneled8xSpec σ).activation = σ :=
  rfl

/-- The 8x funneled autoencoder has matching input and output dimension `2000`. -/
theorem funneled8x_autoencoder_dim (σ : Fin 5 → ℝ → ℝ) :
    (funneled8xSpec σ).width 0 = 2000 ∧ (funneled8xSpec σ).width (Fin.last 6) = 2000 :=
  ⟨rfl, rfl⟩

/-- Layer `3` of the 8x funneled autoencoder has width `250`, yielding compression factor
`2000 / 250 = 8` and strict bottleneck `width 3 < width 0`. -/
theorem funneled8x_bottleneck (σ : Fin 5 → ℝ → ℝ) :
    (funneled8xSpec σ).width 3 = 250 ∧ 2000 / 250 = 8 ∧
      (funneled8xSpec σ).width 3 < (funneled8xSpec σ).width 0 := by
  refine ⟨rfl, by norm_num, ?_⟩
  change (250 : ℕ) < 2000
  decide

/-- No continuous 8x funneled autoencoder can realize a bijection `ℝ²⁰⁰⁰ → ℝ²⁰⁰⁰`. -/
theorem funneled8x_not_bijective (σ : Fin 5 → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (funneled8xSpec σ).Parameters) :
    ¬ Function.Bijective ((funneled8xSpec σ).realize θ) :=
  mlp_not_bijective_of_bottleneck (funneled8xSpec σ) hσ 3
    (funneled8x_bottleneck σ).2.2 θ

/-- Concrete `Real.tanh` specialization of `funneled8x_not_bijective`. -/
theorem funneled8x_tanh_not_bijective
    (θ : (funneled8xSpec (fun _ ↦ Real.tanh)).Parameters) :
    ¬ Function.Bijective ((funneled8xSpec (fun _ ↦ Real.tanh)).realize θ) :=
  funneled8x_not_bijective (fun _ ↦ Real.tanh) (fun _ ↦ Real.continuous_tanh) θ

/-- No continuous 8x funneled autoencoder can be injective on any nonempty open subset of
`ℝ²⁰⁰⁰`. -/
theorem funneled8x_not_injOn_open (σ : Fin 5 → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (funneled8xSpec σ).Parameters) {U : Set (Fin 2000 → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ Set.InjOn ((funneled8xSpec σ).realize θ) U :=
  mlp_not_injOn_of_bottleneck (funneled8xSpec σ) hσ 3
    (funneled8x_bottleneck σ).2.2 θ hU_open hU_ne

/-- Prepends and appends external input/output dimension `n` around a hidden-layer width list
`hidden` (matching the literal "hidden layer widths" reading of `template.tex:226–232`). -/
@[expose] def funneledWithIOWidths (n : ℕ) {k : ℕ} (hidden : Fin k → ℕ) : Fin (k + 2) → ℕ :=
  Fin.cons n (Fin.snoc hidden n)

/-- Depth-12 MLP specification placing all `11` tabulated 16x widths strictly in hidden layers
between input and output layers of width `n`. -/
@[expose] def funneled16xHiddenWithIOSpec (n : ℕ) (σ : Fin 11 → ℝ → ℝ) : MLPSpec ℝ 12 where
  width := funneledWithIOWidths n funneled16xWidths
  activation := σ

/-- Under the literal hidden-layer reading (`funneled16xHiddenWithIOSpec`), no continuous 16x
funneled autoencoder with input/output dimension `n > 125` (including `n = 784` and `n = 2000`)
is bijective or locally injective on any nonempty open set. -/
theorem funneled16xHiddenWithIO_not_bijective_and_not_injOn {n : ℕ} (hn : 125 < n)
    (σ : Fin 11 → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (funneled16xHiddenWithIOSpec n σ).Parameters) :
    ¬ Function.Bijective ((funneled16xHiddenWithIOSpec n σ).realize θ) ∧
      ∀ {U : Set (Fin n → ℝ)}, IsOpen U → U.Nonempty →
        ¬ Set.InjOn ((funneled16xHiddenWithIOSpec n σ).realize θ) U := by
  have h0 : (funneled16xHiddenWithIOSpec n σ).width 0 = n := rfl
  have h6 : (funneled16xHiddenWithIOSpec n σ).width 6 = 125 := rfl
  have hb : (funneled16xHiddenWithIOSpec n σ).width 6 <
      (funneled16xHiddenWithIOSpec n σ).width 0 := by
    rw [h0, h6]
    exact hn
  exact ⟨mlp_not_bijective_of_bottleneck _ hσ 6 hb θ,
    fun hU_open hU_ne ↦ mlp_not_injOn_of_bottleneck _ hσ 6 hb θ hU_open hU_ne⟩

/-- Depth-8 MLP specification placing all `7` tabulated 8x widths strictly in hidden layers between
input and output layers of width `n`. -/
@[expose] def funneled8xHiddenWithIOSpec (n : ℕ) (σ : Fin 7 → ℝ → ℝ) : MLPSpec ℝ 8 where
  width := funneledWithIOWidths n funneled8xWidths
  activation := σ

/-- Under the literal hidden-layer reading (`funneled8xHiddenWithIOSpec`), no continuous 8x
funneled autoencoder with input/output dimension `n > 250` (including `n = 784` and `n = 2000`)
is bijective or locally injective on any nonempty open set. -/
theorem funneled8xHiddenWithIO_not_bijective_and_not_injOn {n : ℕ} (hn : 250 < n)
    (σ : Fin 7 → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (funneled8xHiddenWithIOSpec n σ).Parameters) :
    ¬ Function.Bijective ((funneled8xHiddenWithIOSpec n σ).realize θ) ∧
      ∀ {U : Set (Fin n → ℝ)}, IsOpen U → U.Nonempty →
        ¬ Set.InjOn ((funneled8xHiddenWithIOSpec n σ).realize θ) U := by
  have h0 : (funneled8xHiddenWithIOSpec n σ).width 0 = n := rfl
  have h4 : (funneled8xHiddenWithIOSpec n σ).width 4 = 250 := rfl
  have hb : (funneled8xHiddenWithIOSpec n σ).width 4 <
      (funneled8xHiddenWithIOSpec n σ).width 0 := by
    rw [h0, h4]
    exact hn
  exact ⟨mlp_not_bijective_of_bottleneck _ hσ 4 hb θ,
    fun hU_open hU_ne ↦ mlp_not_injOn_of_bottleneck _ hσ 4 hb θ hU_open hU_ne⟩

/-- Fully connected GAN generator architecture of depth `L ≥ 1` mapping `ℝ¹⁰⁰ → ℝ⁷⁶⁸` with
hidden widths `hidden` and hidden activations `σ`. -/
@[expose] def ganGeneratorSpec (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) : MLPSpec ℝ L where
  width i :=
    if h0 : i = 0 then 100
    else if hlast : i = Fin.last L then 768
    else hidden ⟨i.1 - 1, by
      have hi0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hil : i.1 ≠ L := fun h ↦ hlast (Fin.ext h)
      omega⟩
  activation := σ

/-- Definitional unfolding of `ganGeneratorSpec`. -/
theorem ganGeneratorSpec_def (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    ganGeneratorSpec L hL hidden σ =
      { width := fun i ↦
          if h0 : i = 0 then 100
          else if hlast : i = Fin.last L then 768
          else hidden ⟨i.1 - 1, by
            have hi0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have hil : i.1 ≠ L := fun h ↦ hlast (Fin.ext h)
            omega⟩
        activation := σ } :=
  rfl

/-- Hidden activations of `ganGeneratorSpec` equal `σ`. -/
@[simp]
theorem ganGeneratorSpec_activation (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    (ganGeneratorSpec L hL hidden σ).activation = σ :=
  rfl

/-- Input width of `ganGeneratorSpec` is `100`. -/
theorem ganGeneratorSpec_width_zero (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    (ganGeneratorSpec L hL hidden σ).width 0 = 100 := by
  simp [ganGeneratorSpec]

/-- Output width of `ganGeneratorSpec` is `768`. -/
theorem ganGeneratorSpec_width_last (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    (ganGeneratorSpec L hL hidden σ).width (Fin.last L) = 768 := by
  have hne : (Fin.last L : Fin (L + 1)) ≠ 0 := by
    intro h
    have hv : L = 0 := congrArg Fin.val h
    omega
  simp [ganGeneratorSpec, hne]

/-- Any continuous MLP with GAN generator input width `100` and output width `768` cannot
realize a bijection. -/
theorem ganGenerator_not_bijective_of_widths {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j))
    (h0 : A.width 0 = 100) (hlast : A.width (Fin.last L) = 768) (θ : A.Parameters) :
    ¬ Function.Bijective (A.realize θ) :=
  mlp_not_bijective_of_width_ne A hσ (by rw [h0, hlast]; decide) θ

/-- No continuous GAN generator `ℝ¹⁰⁰ → ℝ⁷⁶⁸` can realize a bijection. -/
theorem ganGeneratorSpec_not_bijective (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (ganGeneratorSpec L hL hidden σ).Parameters) :
    ¬ Function.Bijective ((ganGeneratorSpec L hL hidden σ).realize θ) :=
  ganGenerator_not_bijective_of_widths (ganGeneratorSpec L hL hidden σ) hσ
    (ganGeneratorSpec_width_zero L hL hidden σ) (ganGeneratorSpec_width_last L hL hidden σ) θ

/-- Concrete depth-2 `Real.tanh` witness for `ganGeneratorSpec`: with hidden width `256` and
all-ones weights and biases, the generator is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞` smooth)
and not bijective. -/
theorem ganGenerator_tanh_not_bijective_witness :
    let G := ganGeneratorSpec 2 (by decide) ![256] (fun _ ↦ Real.tanh)
    let θ : G.Parameters := fun _ ↦ (Matrix.of fun _ _ ↦ 1, fun _ ↦ 1)
    ContDiff ℝ ⊤ (G.realize θ) ∧ ¬ Function.Bijective (G.realize θ) := by
  intro G θ
  exact ⟨contDiff_realize_tanh G (fun _ ↦ rfl) θ,
    ganGeneratorSpec_not_bijective 2 (by decide) ![256] (fun _ ↦ Real.tanh)
      (fun _ ↦ Real.continuous_tanh) θ⟩

/-- Fully connected GAN discriminator architecture of depth `L ≥ 1` mapping `ℝ⁷⁶⁸ → ℝ¹` with
hidden widths `hidden` and hidden activations `σ`. -/
@[expose] def ganDiscriminatorSpec (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) : MLPSpec ℝ L where
  width i :=
    if h0 : i = 0 then 768
    else if hlast : i = Fin.last L then 1
    else hidden ⟨i.1 - 1, by
      have hi0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hil : i.1 ≠ L := fun h ↦ hlast (Fin.ext h)
      omega⟩
  activation := σ

/-- Definitional unfolding of `ganDiscriminatorSpec`. -/
theorem ganDiscriminatorSpec_def (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    ganDiscriminatorSpec L hL hidden σ =
      { width := fun i ↦
          if h0 : i = 0 then 768
          else if hlast : i = Fin.last L then 1
          else hidden ⟨i.1 - 1, by
            have hi0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have hil : i.1 ≠ L := fun h ↦ hlast (Fin.ext h)
            omega⟩
        activation := σ } :=
  rfl

/-- Hidden activations of `ganDiscriminatorSpec` equal `σ`. -/
@[simp]
theorem ganDiscriminatorSpec_activation (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    (ganDiscriminatorSpec L hL hidden σ).activation = σ :=
  rfl

/-- Input width of `ganDiscriminatorSpec` is `768`. -/
theorem ganDiscriminatorSpec_width_zero (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    (ganDiscriminatorSpec L hL hidden σ).width 0 = 768 := by
  simp [ganDiscriminatorSpec]

/-- Output width of `ganDiscriminatorSpec` is `1`. -/
theorem ganDiscriminatorSpec_width_last (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) :
    (ganDiscriminatorSpec L hL hidden σ).width (Fin.last L) = 1 := by
  have hne : (Fin.last L : Fin (L + 1)) ≠ 0 := by
    intro h
    have hv : L = 0 := congrArg Fin.val h
    omega
  simp [ganDiscriminatorSpec, hne]

/-- Any continuous MLP with GAN discriminator input width `768` and output width `1` cannot
realize a bijection. -/
theorem ganDiscriminator_not_bijective_of_widths {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j))
    (h0 : A.width 0 = 768) (hlast : A.width (Fin.last L) = 1) (θ : A.Parameters) :
    ¬ Function.Bijective (A.realize θ) :=
  mlp_not_bijective_of_width_ne A hσ (by rw [h0, hlast]; decide) θ

/-- Any continuous MLP with GAN discriminator input width `768` and output width `1` cannot be
injective on any nonempty open set `U ⊆ ℝ⁷⁶⁸`. -/
theorem ganDiscriminator_not_injOn_of_widths {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, Continuous (A.activation j))
    (h0 : A.width 0 = 768) (hlast : A.width (Fin.last L) = 1) (θ : A.Parameters)
    {U : Set (Fin (A.width 0) → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ Set.InjOn (A.realize θ) U :=
  mlp_not_injOn_of_width_gt A hσ (by rw [h0, hlast]; decide) θ hU_open hU_ne

/-- No continuous GAN discriminator `ℝ⁷⁶⁸ → ℝ¹` can realize a bijection. -/
theorem ganDiscriminatorSpec_not_bijective (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (ganDiscriminatorSpec L hL hidden σ).Parameters) :
    ¬ Function.Bijective ((ganDiscriminatorSpec L hL hidden σ).realize θ) :=
  ganDiscriminator_not_bijective_of_widths (ganDiscriminatorSpec L hL hidden σ) hσ
    (ganDiscriminatorSpec_width_zero L hL hidden σ)
    (ganDiscriminatorSpec_width_last L hL hidden σ) θ

/-- No continuous GAN discriminator `ℝ⁷⁶⁸ → ℝ¹` can be injective on any nonempty open subset
of `ℝ⁷⁶⁸`. -/
theorem ganDiscriminatorSpec_not_injOn_open (L : ℕ) (hL : 1 ≤ L) (hidden : Fin (L - 1) → ℕ)
    (σ : Fin (L - 1) → ℝ → ℝ) (hσ : ∀ j, Continuous (σ j))
    (θ : (ganDiscriminatorSpec L hL hidden σ).Parameters)
    {U : Set (Fin ((ganDiscriminatorSpec L hL hidden σ).width 0) → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ Set.InjOn ((ganDiscriminatorSpec L hL hidden σ).realize θ) U :=
  ganDiscriminator_not_injOn_of_widths (ganDiscriminatorSpec L hL hidden σ) hσ
    (ganDiscriminatorSpec_width_zero L hL hidden σ)
    (ganDiscriminatorSpec_width_last L hL hidden σ) θ hU_open hU_ne

/-- Concrete depth-2 `Real.tanh` witness for `ganDiscriminatorSpec`: with hidden width `256`
and all-ones weights and biases, the discriminator is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`
smooth) and not bijective. -/
theorem ganDiscriminator_tanh_not_bijective_witness :
    let D := ganDiscriminatorSpec 2 (by decide) ![256] (fun _ ↦ Real.tanh)
    let θ : D.Parameters := fun _ ↦ (Matrix.of fun _ _ ↦ 1, fun _ ↦ 1)
    ContDiff ℝ ⊤ (D.realize θ) ∧ ¬ Function.Bijective (D.realize θ) := by
  intro D θ
  exact ⟨contDiff_realize_tanh D (fun _ ↦ rfl) θ,
    ganDiscriminatorSpec_not_bijective 2 (by decide) ![256] (fun _ ↦ Real.tanh)
      (fun _ ↦ Real.continuous_tanh) θ⟩

end ConcreteArchitectures

/-! ### Overcomplete Autoencoder Continuous-Bijection Contrast -/

section OvercompleteContrast

/-- Scalar leaky-ReLU activation with negative slope `α` (`t ↦ t` for `0 ≤ t` and `α * t` for
`t < 0`). -/
@[expose] noncomputable def leakyRelu (α : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then t else α * t

/-- Definitional unfolding of `leakyRelu`. -/
theorem leakyRelu_def (α t : ℝ) :
    leakyRelu α t = if 0 ≤ t then t else α * t :=
  rfl

/-- On nonnegative reals, `leakyRelu α` is the identity. -/
@[simp, grind =]
theorem leakyRelu_of_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    leakyRelu α t = t := by
  simp [leakyRelu, ht]

/-- On negative reals, `leakyRelu α` multiplies by `α`. -/
@[simp, grind =]
theorem leakyRelu_of_neg (α : ℝ) {t : ℝ} (ht : t < 0) :
    leakyRelu α t = α * t := by
  simp [leakyRelu, ht.not_ge]

/-- `leakyRelu α 0 = 0`. -/
theorem leakyRelu_zero (α : ℝ) : leakyRelu α 0 = 0 :=
  leakyRelu_of_nonneg α le_rfl

/-- Representation of `leakyRelu α` in terms of `max 0 t` and `min 0 t`. -/
theorem leakyRelu_eq_max_min (α t : ℝ) :
    leakyRelu α t = max 0 t + α * min 0 t := by
  by_cases ht : 0 ≤ t
  · simp [ht]
  · have hlt : t < 0 := lt_of_not_ge ht
    simp [hlt, hlt.le]

/-- `leakyRelu α` is continuous on `ℝ` for every slope `α : ℝ`. -/
theorem continuous_leakyRelu (α : ℝ) : Continuous (leakyRelu α) := by
  have heq : leakyRelu α = fun t : ℝ ↦ max 0 t + α * min 0 t :=
    funext (leakyRelu_eq_max_min α)
  rw [heq]
  exact (continuous_const.max continuous_id).add
    (continuous_const.mul (continuous_const.min continuous_id))

/-- `leakyRelu α` is strictly increasing whenever `0 < α`. -/
theorem strictMono_leakyRelu {α : ℝ} (hα : 0 < α) : StrictMono (leakyRelu α) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab.le
    simpa [ha, hb] using hab
  · have ha_neg : a < 0 := lt_of_not_ge ha
    by_cases hb : 0 ≤ b
    · have hmul : α * a < 0 := mul_neg_of_pos_of_neg hα ha_neg
      rw [leakyRelu_of_neg α ha_neg, leakyRelu_of_nonneg α hb]
      exact hmul.trans_le hb
    · have hb_neg : b < 0 := lt_of_not_ge hb
      rw [leakyRelu_of_neg α ha_neg, leakyRelu_of_neg α hb_neg]
      exact mul_lt_mul_of_pos_left hab hα

/-- `leakyRelu α` is bijective on `ℝ` whenever `0 < α`. -/
theorem bijective_leakyRelu {α : ℝ} (hα : 0 < α) : Function.Bijective (leakyRelu α) := by
  refine ⟨(strictMono_leakyRelu hα).injective, fun y ↦ ?_⟩
  by_cases hy : 0 ≤ y
  · exact ⟨y, leakyRelu_of_nonneg α hy⟩
  · have hy_neg : y < 0 := lt_of_not_ge hy
    have hdiv_neg : y / α < 0 := div_neg_of_neg_of_pos hy_neg hα
    refine ⟨y / α, ?_⟩
    rw [leakyRelu_of_neg α hdiv_neg, mul_div_cancel₀ y hα.ne']

/-- Depth-2 overcomplete autoencoder specification mapping `ℝⁿ → ℝᵐ → ℝⁿ` with leaky-ReLU
(`α = 1 / 2`) hidden activation. -/
@[expose] noncomputable def overcompleteSpec (n m : ℕ) : MLPSpec ℝ 2 where
  width := ![n, m, n]
  activation := fun _ ↦ leakyRelu (1 / 2)

/-- Definitional unfolding of `overcompleteSpec`. -/
theorem overcompleteSpec_def (n m : ℕ) :
    overcompleteSpec n m = ⟨![n, m, n], fun _ ↦ leakyRelu (1 / 2)⟩ :=
  rfl

/-- Widths of `overcompleteSpec n m` are `![n, m, n]`. -/
@[simp]
theorem overcompleteSpec_width (n m : ℕ) :
    (overcompleteSpec n m).width = ![n, m, n] :=
  rfl

/-- Hidden activation of `overcompleteSpec n m` is `leakyRelu (1 / 2)`. -/
@[simp]
theorem overcompleteSpec_activation (n m : ℕ) (j : Fin 1) :
    (overcompleteSpec n m).activation j = leakyRelu (1 / 2) :=
  rfl

/-- Non-identity affine parameters for `overcompleteSpec n m`: layer `0` embeds `ℝⁿ` into the
first `n` coordinates of `ℝᵐ`, and layer `1` extracts those `n` coordinates scaled by `2`. -/
@[expose] def overcompleteParams (n m : ℕ) : (overcompleteSpec n m).Parameters
  | 0 => (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i.1 = j.1 then (1 : ℝ) else 0, 0)
  | 1 => (Matrix.of fun (i : Fin n) (j : Fin m) ↦ if i.1 = j.1 then (2 : ℝ) else 0, 0)

/-- Definitional unfolding of `overcompleteParams`. -/
theorem overcompleteParams_def (n m : ℕ) :
    overcompleteParams n m = fun
      | 0 => (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i.1 = j.1 then (1 : ℝ) else 0, 0)
      | 1 => (Matrix.of fun (i : Fin n) (j : Fin m) ↦ if i.1 = j.1 then (2 : ℝ) else 0, 0) :=
  rfl

/-- Layer-0 parameters of `overcompleteParams`. -/
@[simp]
theorem overcompleteParams_zero (n m : ℕ) :
    overcompleteParams n m 0 =
      (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i.1 = j.1 then (1 : ℝ) else 0, 0) :=
  rfl

/-- Layer-1 parameters of `overcompleteParams`. -/
@[simp]
theorem overcompleteParams_one (n m : ℕ) :
    overcompleteParams n m 1 =
      (Matrix.of fun (i : Fin n) (j : Fin m) ↦ if i.1 = j.1 then (2 : ℝ) else 0, 0) :=
  rfl

private lemma overcompleteParams_mulVec_zero {n m : ℕ} (x : Fin n → ℝ) (i : Fin m) :
    Matrix.mulVec (overcompleteParams n m 0).1 x i =
      if hi : i.1 < n then x ⟨i.1, hi⟩ else 0 := by
  change ∑ j : Fin n, (if i.1 = j.1 then (1 : ℝ) else 0) * x j = _
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp
    · intro j _ hj; simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 ≠ j.1 from fun h ↦ hi (h ▸ j.isLt)]

private lemma overcompleteParams_mulVec_one {n m : ℕ} (hnm : n ≤ m) (h : Fin m → ℝ)
    (i : Fin n) :
    Matrix.mulVec (overcompleteParams n m 1).1 h i =
      2 * h ⟨i.1, lt_of_lt_of_le i.isLt hnm⟩ := by
  change ∑ j : Fin m, (if i.1 = j.1 then (2 : ℝ) else 0) * h j = _
  rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.isLt hnm⟩]
  · simp
  · intro j _ hj; simp [show i.1 ≠ j.1 from fun hEq ↦ hj (Fin.ext hEq.symm)]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact closed-form evaluation of `overcompleteSpec n m` at `overcompleteParams n m` whenever
`n ≤ m`: each coordinate is transformed by `t ↦ 2 * leakyRelu (1 / 2) t`. -/
theorem overcompleteParams_realize {n m : ℕ} (hnm : n ≤ m) (x : Fin n → ℝ) :
    (overcompleteSpec n m).realize (overcompleteParams n m) x =
      fun i ↦ 2 * leakyRelu (1 / 2) (x i) := by
  have h0 : (overcompleteSpec n m).evalPrefix (overcompleteParams n m) x 0 = x :=
    MLPSpec.evalPrefix_zero _ _ _
  have h1 : (overcompleteSpec n m).evalPrefix (overcompleteParams n m) x (Fin.succ 0) =
      fun j : Fin m ↦ leakyRelu (1 / 2) (if hj : j.1 < n then x ⟨j.1, hj⟩ else 0) := by
    refine (MLPSpec.evalPrefix_succ _ _ _ 0).trans (funext fun j ↦ ?_)
    have hact0 : (overcompleteSpec n m).layerActivation (Fin.castSucc 0) = leakyRelu (1 / 2) :=
      MLPSpec.layerActivation_castSucc (overcompleteSpec n m) 0
    change (overcompleteSpec n m).layerActivation (Fin.castSucc 0)
        (Matrix.mulVec (overcompleteParams n m 0).1
          ((overcompleteSpec n m).evalPrefix (overcompleteParams n m) x 0) j +
          (overcompleteParams n m 0).2 j) = _
    rw [hact0, h0]
    have hm0 : Matrix.mulVec (overcompleteParams n m 0).1 x j =
        if hj : j.1 < n then x ⟨j.1, hj⟩ else 0 :=
      overcompleteParams_mulVec_zero x j
    have hb0 : (overcompleteParams n m 0).2 j = 0 := rfl
    rw [hm0, hb0, add_zero]
  refine (MLPSpec.realize_succ _ _ _).trans ?_
  change Matrix.mulVec (overcompleteParams n m 1).1
      ((overcompleteSpec n m).evalPrefix (overcompleteParams n m) x (Fin.succ 0)) +
      (overcompleteParams n m 1).2 = _
  rw [h1]
  funext i
  have hb1 : (overcompleteParams n m 1).2 i = 0 := rfl
  simp only [Pi.add_apply, hb1, add_zero]
  have hm1 : Matrix.mulVec (overcompleteParams n m 1).1
      (fun j : Fin m ↦ leakyRelu (1 / 2) (if hj : j.1 < n then x ⟨j.1, hj⟩ else 0)) i =
      2 * leakyRelu (1 / 2) (if hi : i.1 < n then x ⟨i.1, hi⟩ else 0) :=
    overcompleteParams_mulVec_one hnm _ i
  rw [hm1]
  have hi : i.1 < n := i.isLt
  simp only [hi, ↓reduceDIte]
  exact congrArg (fun idx : Fin n ↦ 2 * leakyRelu (1 / 2) (x idx)) (Fin.ext rfl)

/-- `overcompleteSpec n m` at `overcompleteParams n m` is continuous for every `n, m`. -/
theorem continuous_overcompleteParams (n m : ℕ) :
    Continuous ((overcompleteSpec n m).realize (overcompleteParams n m)) :=
  continuous_realize_of_continuous (overcompleteSpec n m)
    (fun _ ↦ continuous_leakyRelu (1 / 2)) (overcompleteParams n m)

/-- Whenever `n ≤ m`, `overcompleteSpec n m` at `overcompleteParams n m` realizes a global
bijection `ℝⁿ → ℝⁿ`. -/
theorem bijective_overcompleteParams {n m : ℕ} (hnm : n ≤ m) :
    Function.Bijective ((overcompleteSpec n m).realize (overcompleteParams n m)) := by
  have hmul : Function.Bijective (fun t : ℝ ↦ (2 : ℝ) * t) :=
    ⟨fun _ _ h ↦ by linarith, fun y ↦ ⟨y / 2, by ring⟩⟩
  have hbij_coord : Function.Bijective (fun t : ℝ ↦ 2 * leakyRelu (1 / 2) t) :=
    hmul.comp (bijective_leakyRelu (by norm_num))
  have hpi : Function.Bijective (fun (x : Fin n → ℝ) (i : Fin n) ↦
      2 * leakyRelu (1 / 2) (x i)) := by
    refine ⟨fun x y hxy ↦ funext fun i ↦ hbij_coord.injective (congrFun hxy i), fun y ↦ ?_⟩
    choose g hg using fun i ↦ hbij_coord.surjective (y i)
    exact ⟨g, funext hg⟩
  have hfun : (overcompleteSpec n m).realize (overcompleteParams n m) =
      fun x i ↦ 2 * leakyRelu (1 / 2) (x i) :=
    funext (overcompleteParams_realize hnm)
  rw [hfun]
  exact hpi

/-- Whenever `1 ≤ n ≤ m`, `overcompleteSpec n m` at `overcompleteParams n m` is strictly not
the identity function. -/
theorem overcompleteParams_ne_id {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (overcompleteSpec n m).realize (overcompleteParams n m) ≠ id := by
  intro hid
  have hval :
      (overcompleteSpec n m).realize (overcompleteParams n m) (fun _ : Fin n ↦ (1 : ℝ)) ⟨0, hn⟩ =
        (1 : ℝ) :=
    congrFun (congrFun hid (fun _ ↦ (1 : ℝ))) ⟨0, hn⟩
  rw [overcompleteParams_realize hnm] at hval
  simp only [leakyRelu_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1)] at hval
  norm_num at hval

/-- Concrete `![2, 4, 2]` overcomplete autoencoder specification (`n = 2 < m = 4`). -/
@[expose] noncomputable def overcomplete242Spec : MLPSpec ℝ 2 :=
  overcompleteSpec 2 4

/-- Definitional unfolding of `overcomplete242Spec`. -/
theorem overcomplete242Spec_def :
    overcomplete242Spec = overcompleteSpec 2 4 :=
  rfl

/-- Explicit parameters for the `![2, 4, 2]` overcomplete autoencoder. -/
@[expose] def overcomplete242Params : overcomplete242Spec.Parameters :=
  overcompleteParams 2 4

/-- Definitional unfolding of `overcomplete242Params`. -/
theorem overcomplete242Params_def :
    overcomplete242Params = overcompleteParams 2 4 :=
  rfl

/-- Exact closed-form evaluation of `overcomplete242Spec` at `overcomplete242Params`: each
coordinate is transformed by `t ↦ 2 * leakyRelu (1 / 2) t`. -/
theorem overcomplete242_realize (x : Fin 2 → ℝ) :
    overcomplete242Spec.realize overcomplete242Params x = fun i ↦ 2 * leakyRelu (1 / 2) (x i) :=
  overcompleteParams_realize (by decide) x

/-- Concrete non-bottlenecked autoencoder contrast: the `![2, 4, 2]` leaky-ReLU network at
`overcomplete242Params` is continuous, bijective, and strictly distinct from the identity map. -/
theorem overcomplete242_bijective_ne_id :
    Continuous (overcomplete242Spec.realize overcomplete242Params) ∧
      Function.Bijective (overcomplete242Spec.realize overcomplete242Params) ∧
      overcomplete242Spec.realize overcomplete242Params ≠ id :=
  ⟨continuous_overcompleteParams 2 4, bijective_overcompleteParams (by decide),
    overcompleteParams_ne_id (by decide) (by decide)⟩

end OvercompleteContrast

/-! ### Unified Expansion-Ratio and Effective-Bijectivity Bridges -/

section UnifiedBridges

/-- General `C^k` (`k ≠ 0`) bridge to `ExpansionRatio`: if an MLP specification `A` has `C^k`
hidden activations (`k ≠ 0`), `0 < A.width 0`, and its Fréchet derivative along `ξ ≠ 0` is
nonzero at `x`, then `expansionRatio` converges to a finite constant as `η → 0⁺` and cannot
diverge to `∞`. -/
theorem contDiff_mlp_expansionRatio_tendsto_of_order {L : ℕ} (A : MLPSpec ℝ L)
    {k : WithTop ℕ∞} (hk : k ≠ 0) (hσ : ∀ j, ContDiff ℝ k (A.activation j))
    (hwidth : 0 < A.width 0) (θ : A.Parameters) (x : Fin (A.width 0) → ℝ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin (A.width 0) → ℝ) (hξ : ξ ≠ 0)
    (hDξ : fderiv ℝ
      (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
        WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
      (WithLp.toLp 1 x) (WithLp.toLp 1 ξ) ≠ 0) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ A.realize p z) x
        (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
            WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
          (WithLp.toLp 1 x) (WithLp.toLp 1 (g ∘ grad))‖ / (A.width 0 : ℝ)) /
        (‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
            WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
          (WithLp.toLp 1 x) (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖))) ∧
    ¬ Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ A.realize p z) x
        (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let e₁ : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) →L[ℝ] (Fin (A.width 0) → ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin (A.width 0) ↦ ℝ)).toContinuousLinearMap
  let e₂ : (Fin (A.width (Fin.last L)) → ℝ) →L[ℝ]
      PiLp 1 (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ
      (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ)).symm.toContinuousLinearMap
  have hdiff : Differentiable ℝ (A.realize θ) :=
    (contDiff_realize A hσ θ).differentiable hk
  have hcomp_diff : Differentiable ℝ
      (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
        WithLp.toLp 1 (A.realize θ (WithLp.ofLp z))) :=
    e₂.differentiable.comp (hdiff.comp e₁.differentiable)
  have hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
        WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
      (fderiv ℝ
        (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
          WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
        (WithLp.toLp 1 x))
      (WithLp.toLp 1 x) :=
    (hcomp_diff (WithLp.toLp 1 x)).hasFDerivAt
  refine ⟨?_, ?_⟩
  · exact tendsto_expansionRatio_nhdsGT_of_hasFDerivAt
      (fun z p ↦ A.realize p z) x θ hg grad ξ hwidth hξ hD hDξ
  · exact not_tendsto_atTop_expansionRatio_of_hasFDerivAt
      (fun z p ↦ A.realize p z) x θ hg grad ξ hwidth hξ hD hDξ

/-- For any `MLPSpec ℝ L` with real-analytic (`ContDiff ℝ ⊤`, i.e., `n = ω = ⊤`, hence `C^∞`
smooth) hidden activations, `0 < A.width 0`, and non-vanishing Fréchet directional derivative
along `ξ ≠ 0` at `x`, the FGSM-vs-random expansion ratio converges to a finite constant and cannot
diverge to `∞` as `η → 0⁺` (see `contDiff_mlp_expansionRatio_tendsto_of_order` for general `C^k`
with `k ≠ 0`, including `k = ∞`). -/
theorem contDiff_mlp_expansionRatio_tendsto {L : ℕ} (A : MLPSpec ℝ L)
    (hσ : ∀ j, ContDiff ℝ ⊤ (A.activation j))
    (hwidth : 0 < A.width 0) (θ : A.Parameters) (x : Fin (A.width 0) → ℝ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin (A.width 0) → ℝ) (hξ : ξ ≠ 0)
    (hDξ : fderiv ℝ
      (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
        WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
      (WithLp.toLp 1 x) (WithLp.toLp 1 ξ) ≠ 0) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ A.realize p z) x
        (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
            WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
          (WithLp.toLp 1 x) (WithLp.toLp 1 (g ∘ grad))‖ / (A.width 0 : ℝ)) /
        (‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
            WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
          (WithLp.toLp 1 x) (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖))) ∧
    ¬ Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ A.realize p z) x
        (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  contDiff_mlp_expansionRatio_tendsto_of_order A (by simp) hσ hwidth θ x hg grad ξ hξ hDξ

/-- Specialization of `contDiff_mlp_expansionRatio_tendsto` to `Real.tanh` hidden activations. -/
theorem tanh_mlp_expansionRatio_tendsto {L : ℕ} (A : MLPSpec ℝ L)
    (htanh : ∀ j, A.activation j = Real.tanh)
    (hwidth : 0 < A.width 0) (θ : A.Parameters) (x : Fin (A.width 0) → ℝ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin (A.width 0) → ℝ) (hξ : ξ ≠ 0)
    (hDξ : fderiv ℝ
      (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
        WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
      (WithLp.toLp 1 x) (WithLp.toLp 1 ξ) ≠ 0) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ A.realize p z) x
        (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
            WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
          (WithLp.toLp 1 x) (WithLp.toLp 1 (g ∘ grad))‖ / (A.width 0 : ℝ)) /
        (‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin (A.width 0) ↦ ℝ) ↦
            WithLp.toLp 1 (A.realize θ (WithLp.ofLp z)))
          (WithLp.toLp 1 x) (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖))) ∧
    ¬ Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ A.realize p z) x
        (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  contDiff_mlp_expansionRatio_tendsto A (fun j ↦ by rw [htanh j]; exact Real.contDiff_tanh)
    hwidth θ x hg grad ξ hξ hDξ

/-- Joint witness on `witnessMLP` from `EffectiveBijectivity`: at `witnessParams`, the model
is simultaneously effectively injective on the finite dataset `witnessInputs` (`0 < d_m`),
globally continuous, and globally non-bijective. -/
theorem witnessMLP_effectively_injective_and_not_bijective :
    0 < minPairwiseOutputDist witnessModel witnessInputs witnessParams ∧
      Continuous (fun v ↦ witnessModel v witnessParams) ∧
      ¬ Function.Bijective (fun v ↦ witnessModel v witnessParams) := by
  have hreal : (fun v ↦ witnessModel v witnessParams) = witnessMLP.realize witnessParams :=
    funext fun v ↦ witnessModel_def v witnessParams
  have hcont : Continuous (fun v ↦ witnessModel v witnessParams) := by
    rw [hreal]
    exact continuous_realize_tanh witnessMLP witnessMLP_activation witnessParams
  have hne : witnessMLP.width 0 ≠ witnessMLP.width (Fin.last 2) := by
    rw [witnessMLP_width]
    decide
  have hnbij : ¬ Function.Bijective (fun v ↦ witnessModel v witnessParams) := by
    rw [hreal]
    exact mlp_not_bijective_of_width_ne witnessMLP
      (fun j ↦ by rw [witnessMLP_activation j]; exact Real.continuous_tanh) hne witnessParams
  exact ⟨witness_minPairwiseOutputDist_pos, hcont, hnbij⟩

/-- Although `witnessModel (·, witnessParams)` is injective on the finite dataset
`Set.range witnessInputs`, it cannot be injective on any nonempty open subset `U ⊆ ℝ³`. -/
theorem witnessMLP_not_injOn_open {U : Set (Fin 3 → ℝ)} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) :
    Set.InjOn (fun v ↦ witnessModel v witnessParams) (Set.range witnessInputs) ∧
      ¬ Set.InjOn (fun v ↦ witnessModel v witnessParams) U := by
  have hreal : (fun v ↦ witnessModel v witnessParams) = witnessMLP.realize witnessParams :=
    funext fun v ↦ witnessModel_def v witnessParams
  refine ⟨injOn_range_of_minPairwiseOutputDist_pos witness_minPairwiseOutputDist_pos, ?_⟩
  rw [hreal]
  exact mlp_not_injOn_of_width_gt witnessMLP
    (fun j ↦ by rw [witnessMLP_activation j]; exact Real.continuous_tanh)
    (by rw [witnessMLP_width]; decide) witnessParams hU_open hU_ne

/-- Explicit non-degenerate parameters on `witnessMLP` (`ℝ³ → ℝ²` with `Real.tanh`) used to
instantiate `tanh_mlp_expansionRatio_tendsto` with provably nonzero directional derivative. -/
@[expose] def tanhBridgeParams : witnessMLP.Parameters
  | 0 => (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]], 0)
  | 1 => (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]], 0)

/-- Definitional unfolding of `tanhBridgeParams`. -/
theorem tanhBridgeParams_def : tanhBridgeParams = fun
    | 0 => (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]], 0)
    | 1 => (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]], 0) := rfl

/-- Layer-0 parameters of `tanhBridgeParams`. -/
@[simp] theorem tanhBridgeParams_zero :
    tanhBridgeParams 0 = (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]], 0) := rfl

/-- Layer-1 parameters of `tanhBridgeParams`. -/
@[simp] theorem tanhBridgeParams_one :
    tanhBridgeParams 1 = (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]], 0) := rfl

/-- Joint non-vacuity witness for `tanh_mlp_expansionRatio_tendsto` on `witnessMLP`: at
`tanhBridgeParams`, `x = 0`, and `ξ = ![1, 0, 0]`, the Fréchet directional derivative is nonzero,
so `expansionRatio` converges to a finite constant and does not diverge to `∞` as `η → 0⁺`. -/
theorem tanhBridgeParams_expansionRatio_tendsto (grad : Fin 3 → ℝ) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ witnessMLP.realize p z) 0
        (fgsmPerturb 0 η binarySign grad) (randomPerturb 0 η ![1, 0, 0]) tanhBridgeParams)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦
            WithLp.toLp 1 (witnessMLP.realize tanhBridgeParams (WithLp.ofLp z)))
          (WithLp.toLp 1 0) (WithLp.toLp 1 (binarySign ∘ grad))‖ / (3 : ℝ)) /
        (‖fderiv ℝ
          (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦
            WithLp.toLp 1 (witnessMLP.realize tanhBridgeParams (WithLp.ofLp z)))
          (WithLp.toLp 1 0) (WithLp.toLp 1 ![1, 0, 0])‖ /
          ‖WithLp.toLp 1 (![1, 0, 0] : Fin 3 → ℝ)‖))) ∧
    ¬ Tendsto
      (fun η : ℝ ↦ expansionRatio (fun z p ↦ witnessMLP.realize p z) 0
        (fgsmPerturb 0 η binarySign grad) (randomPerturb 0 η ![1, 0, 0]) tanhBridgeParams)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let w0 : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]
  let w1 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  have hreal : ∀ v : Fin 3 → ℝ,
      (witnessMLP.realize tanhBridgeParams v : Fin 2 → ℝ) =
        ![Real.tanh (v 0), Real.tanh (v 1)] := by
    intro v
    have h0 : witnessMLP.evalPrefix tanhBridgeParams v 0 = v :=
      MLPSpec.evalPrefix_zero witnessMLP tanhBridgeParams v
    have hact0 : witnessMLP.layerActivation (Fin.castSucc 0) = Real.tanh :=
      (MLPSpec.layerActivation_castSucc witnessMLP 0).trans (witnessMLP_activation 0)
    have h1 : witnessMLP.evalPrefix tanhBridgeParams v (Fin.succ 0) =
        fun j : Fin 4 ↦ Real.tanh (Matrix.mulVec w0 v j) := by
      refine (MLPSpec.evalPrefix_succ witnessMLP tanhBridgeParams v 0).trans (funext fun j ↦ ?_)
      change witnessMLP.layerActivation (Fin.castSucc 0)
          (Matrix.mulVec (tanhBridgeParams 0).1 (witnessMLP.evalPrefix tanhBridgeParams v 0) j +
            (tanhBridgeParams 0).2 j) = _
      rw [hact0, h0]
      change Real.tanh (Matrix.mulVec w0 v j + (0 : ℝ)) = Real.tanh (Matrix.mulVec w0 v j)
      rw [add_zero]
    have h2 : (witnessMLP.realize tanhBridgeParams v : Fin 2 → ℝ) =
        Matrix.mulVec w1 (witnessMLP.evalPrefix tanhBridgeParams v (Fin.succ 0)) +
          (0 : Fin 2 → ℝ) := (MLPSpec.realize_succ witnessMLP tanhBridgeParams v).trans rfl
    rw [h2, h1, add_zero]
    refine funext fun (k : Fin 2) ↦ ?_
    fin_cases k <;> simp [w0, w1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  let f₀ : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![Real.tanh (v 0), Real.tanh (v 1)]
  let D₀ : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (Fin.castLE (by decide : 2 ≤ 3) k)
  have hD₀ : HasFDerivAt f₀ D₀ 0 := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    have ht : HasDerivAt Real.tanh 1 (0 : ℝ) := by simpa using Real.hasDerivAt_tanh 0
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      (Fin.castLE (by decide : 2 ≤ 3) k)).hasFDerivAt (x := (0 : Fin 3 → ℝ))
    have hc := ht.comp_hasFDerivAt (0 : Fin 3 → ℝ) hp
    rw [one_smul] at hc
    fin_cases k <;> exact hc
  let e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  let e₂ : (Fin 2 → ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  let D : PiLp 1 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) := e₂.comp (D₀.comp e₁)
  have hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ WithLp.toLp 1 (f₀ (WithLp.ofLp z)))
      D (WithLp.toLp 1 0) := by
    have h1 : HasFDerivAt (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ f₀ (WithLp.ofLp z))
        (D₀.comp e₁) (WithLp.toLp 1 0) := by
      change HasFDerivAt (f₀ ∘ e₁) (D₀.comp e₁) (WithLp.toLp 1 0)
      exact hD₀.comp (WithLp.toLp 1 0) e₁.hasFDerivAt
    change HasFDerivAt (e₂ ∘ fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ f₀ (WithLp.ofLp z))
      (e₂.comp (D₀.comp e₁)) (WithLp.toLp 1 0)
    exact e₂.hasFDerivAt.comp (WithLp.toLp 1 0) h1
  have hξ_ne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hDξ_f₀ : fderiv ℝ
      (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ WithLp.toLp 1 (f₀ (WithLp.ofLp z)))
      (WithLp.toLp 1 0) (WithLp.toLp 1 ![1, 0, 0]) ≠ 0 := by
    rw [hD.fderiv]
    intro h0
    have hcoord := congrArg (fun u : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ u 0) h0
    simp [D, e₁, e₂, D₀] at hcoord
  have hDξ : fderiv ℝ
      (fun z : PiLp 1 (fun _ : Fin (witnessMLP.width 0) ↦ ℝ) ↦
        WithLp.toLp 1 (witnessMLP.realize tanhBridgeParams (WithLp.ofLp z)))
      (WithLp.toLp 1 0) (WithLp.toLp 1 ![1, 0, 0]) ≠ 0 := by
    have hfn : (fun v : Fin 3 → ℝ ↦ (witnessMLP.realize tanhBridgeParams v : Fin 2 → ℝ)) = f₀ :=
      funext hreal
    change fderiv ℝ
      (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦
        (WithLp.toLp 1 (witnessMLP.realize tanhBridgeParams (WithLp.ofLp z)) :
          PiLp 1 (fun _ : Fin 2 ↦ ℝ)))
      (WithLp.toLp 1 0) (WithLp.toLp 1 ![1, 0, 0]) ≠ 0
    simpa only [hfn] using hDξ_f₀
  exact tanh_mlp_expansionRatio_tendsto witnessMLP witnessMLP_activation
    (by rw [witnessMLP_width]; decide) tanhBridgeParams 0 isBinarySign_binarySign grad
    ![1, 0, 0] hξ_ne hDξ

end UnifiedBridges

end Papers.arxiv_2304_06575
