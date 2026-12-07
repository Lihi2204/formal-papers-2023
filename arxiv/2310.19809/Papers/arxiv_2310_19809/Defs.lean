module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v3),
   https://arxiv.org/abs/2310.19809v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Sobolev
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Core Operator, Sobolev, and GELU Definitions for MgNO (`arXiv:2310.19809v3`)

This module defines the Sobolev-space neural operator carriers and GELU activation used across the
formalization of Juncai He, Xinliang Liu, and Jinchao Xu,
*MgNO: Efficient Parameterization of Linear Operators via Multigrid* (`arXiv:2310.19809v3`):

## Main declarations

- **Constant Sobolev functions and pointwise Sobolev activation**:
  `Papers.arxiv_2310_19809.constWkp`,
  `Papers.arxiv_2310_19809.IsSobolevActValue`,
  `Papers.arxiv_2310_19809.applySobolevAct`.
- **Shallow and deep neural operators (`eq:snndef`, `eq:dnndef`)**:
  `Papers.arxiv_2310_19809.ShallowNeuralOp`,
  `Papers.arxiv_2310_19809.WkpProd`,
  `Papers.arxiv_2310_19809.blockLinearOp`,
  `Papers.arxiv_2310_19809.toBlockOperators`,
  `Papers.arxiv_2310_19809.DeepHiddenLayer`,
  `Papers.arxiv_2310_19809.DeepNeuralOp`,
  `Papers.arxiv_2310_19809.DeepLayerChain`,
  `Papers.arxiv_2310_19809.DeepNeuralOpVar`.
- **GELU activation**:
  `Papers.arxiv_2310_19809.gelu`,
  `Papers.arxiv_2310_19809.gelu_eq_mul_cdf_gaussianReal`,
  `Papers.arxiv_2310_19809.not_isPolynomialFun_gelu`.

## Source correspondence

- `NOwNeuron.tex` (`\label{eq:snndef}`, L163).
-/

public section

namespace Papers.arxiv_2310_19809

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### 1. Constant Functions and Shallow / Deep Neural Operators on Sobolev Spaces -/

section SobolevOperators

/-- Canonical constant function `x ↦ c` embedded into `TauCeti.Wkp volume Ω 2 k` on a bounded
open set `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def constWkp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (c : ℝ) :
    TauCeti.Wkp volume Ω 2 k :=
  ShallowNetwork.ofContDiffWkp hΩ 2
    (contDiff_const : ContDiff ℝ (k : ℕ∞) fun _ : EuclideanSpace ℝ (Fin d) ↦ c)

/-- Definitional equation for `constWkp`. -/
theorem constWkp_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (c : ℝ) :
    constWkp hΩ k c =
      ShallowNetwork.ofContDiffWkp hΩ 2
        (contDiff_const : ContDiff ℝ (k : ℕ∞) fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  unfold constWkp
  rfl

/-- Almost everywhere on `Ω`, the `L²(Ω)` value of `constWkp hΩ k c` is the constant `c`. -/
theorem constWkp_value_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (c : ℝ) :
    (TauCeti.Wkp.value k (constWkp hΩ k c) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
  ShallowNetwork.ofContDiffWkp_value_ae hΩ
    (contDiff_const : ContDiff ℝ (k : ℕ∞) fun _ : EuclideanSpace ℝ (Fin d) ↦ c)

@[simp]
theorem constWkp_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    constWkp hΩ k 0 = 0 :=
  ShallowNetwork.ofContDiffWkp_zero hΩ

theorem constWkp_add {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (a b : ℝ) :
    constWkp hΩ k (a + b) = constWkp hΩ k a + constWkp hΩ k b :=
  ShallowNetwork.ofContDiffWkp_add hΩ (contDiff_const (c := a)) (contDiff_const (c := b))

theorem constWkp_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (a c : ℝ) :
    constWkp hΩ k (a * c) = a • constWkp hΩ k c :=
  ShallowNetwork.ofContDiffWkp_smul hΩ a (contDiff_const (c := c))

@[simp]
theorem smul_constWkp_one {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (c : ℝ) :
    c • constWkp hΩ k 1 = constWkp hΩ k c := by
  rw [← constWkp_smul hΩ k c 1, mul_one]

/-- On a nonempty bounded open domain `Ω`, `constWkp hΩ k 1 ≠ 0`. -/
theorem constWkp_one_ne_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    constWkp hΩ k 1 ≠ 0 := by
  intro h0
  have hval0 :
      (TauCeti.Wkp.value k (constWkp hΩ k 1) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    have hv : TauCeti.Wkp.value k (constWkp hΩ k 1) = 0 := by
      rw [h0, ← TauCeti.Wkp.valueL_apply, map_zero]
    rw [hv]
    exact Lp.coeFn_zero ℝ 2 _
  have h1_ae : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
    (constWkp_value_ae hΩ k 1).symm.trans hval0
  obtain ⟨x₀, hx₀⟩ := hne
  exact one_ne_zero
    (Measure.eqOn_open_of_ae_eq h1_ae Ω.isOpen continuousOn_const continuousOn_const hx₀)

/-- On a nonempty bounded open domain `Ω`, the constant mode has positive Sobolev norm. -/
theorem constWkp_one_norm_pos {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    0 < ‖constWkp hΩ k 1‖ :=
  norm_pos_iff.mpr (constWkp_one_ne_zero hne hΩ k)

/-- On a nonempty bounded open domain `Ω`, the `L²(Ω)` value of `constWkp hΩ k 1` is nonzero and
has positive norm. -/
theorem constWkp_one_value_norm_pos {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    0 < ‖TauCeti.Wkp.value k (constWkp hΩ k 1)‖ := by
  rw [norm_pos_iff]
  intro h0
  apply constWkp_one_ne_zero hne hΩ k
  apply TauCeti.Wkp.ext k
  rw [h0, ← TauCeti.Wkp.valueL_apply, map_zero]

/-- Pointwise Sobolev realization condition for a scalar activation `σ : ℝ → ℝ`: `w` realizes
`σ ∘ v` if its `L²(Ω)` value equals `x ↦ σ (Wkp.value k v x)` almost everywhere on `Ω`. -/
def IsSobolevActValue {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (k : ℕ) (σ : ℝ → ℝ)
    (v w : TauCeti.Wkp volume Ω 2 k) : Prop :=
  (TauCeti.Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ)
    =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
    fun x ↦ σ (TauCeti.Wkp.value k v x)

@[simp]
theorem isSobolevActValue_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (k : ℕ)
    (σ : ℝ → ℝ) (v w : TauCeti.Wkp volume Ω 2 k) :
    IsSobolevActValue k σ v w ↔
      (TauCeti.Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ σ (TauCeti.Wkp.value k v x) := by
  unfold IsSobolevActValue
  rfl

/-- Uniqueness of the Sobolev realization `w` representing `σ ∘ v` a.e. on `Ω`. -/
theorem IsSobolevActValue.unique {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (k : ℕ)
    {σ : ℝ → ℝ} {v w₁ w₂ : TauCeti.Wkp volume Ω 2 k}
    (h₁ : IsSobolevActValue k σ v w₁) (h₂ : IsSobolevActValue k σ v w₂) :
    w₁ = w₂ :=
  TauCeti.Wkp.ext k (Lp.ext ((isSobolevActValue_iff .. |>.mp h₁).trans
    (isSobolevActValue_iff .. |>.mp h₂).symm))

/-- A constant function `constWkp hΩ k c` always admits `constWkp hΩ k (σ c)` as its exact
pointwise Sobolev activation realization for any scalar function `σ : ℝ → ℝ`. -/
theorem isSobolevActValue_constWkp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (σ : ℝ → ℝ) (c : ℝ) :
    IsSobolevActValue k σ (constWkp hΩ k c) (constWkp hΩ k (σ c)) := by
  rw [isSobolevActValue_iff]
  filter_upwards [constWkp_value_ae hΩ k c, constWkp_value_ae hΩ k (σ c)] with x hc hσc
  rw [hσc, hc]

/-- Canonical totalized pointwise activation operator on `TauCeti.Wkp volume Ω 2 k`: if `σ ∘ v`
represents an element of `TauCeti.Wkp volume Ω 2 k` a.e. on `Ω`, return that unique Sobolev
element; otherwise return `0`. -/
noncomputable def applySobolevAct {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (k : ℕ)
    (σ : ℝ → ℝ) (v : TauCeti.Wkp volume Ω 2 k) : TauCeti.Wkp volume Ω 2 k := by
  classical
  exact if h : ∃ w : TauCeti.Wkp volume Ω 2 k, IsSobolevActValue k σ v w then
    Classical.choose h
  else 0

theorem applySobolevAct_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (k : ℕ)
    (σ : ℝ → ℝ) (v : TauCeti.Wkp volume Ω 2 k) :
    applySobolevAct k σ v =
      @dite _ (∃ w : TauCeti.Wkp volume Ω 2 k, IsSobolevActValue k σ v w)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  unfold applySobolevAct
  rfl

/-- Whenever `w` realizes `σ ∘ v` in `TauCeti.Wkp volume Ω 2 k`, `applySobolevAct k σ v = w`. -/
theorem applySobolevAct_eq_of_isSobolevActValue {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ} {σ : ℝ → ℝ}
    {v w : TauCeti.Wkp volume Ω 2 k} (h : IsSobolevActValue k σ v w) :
    applySobolevAct k σ v = w := by
  have hex : ∃ w' : TauCeti.Wkp volume Ω 2 k, IsSobolevActValue k σ v w' := ⟨w, h⟩
  rw [applySobolevAct_def]
  split_ifs
  exact IsSobolevActValue.unique k (Classical.choose_spec hex) h

/-- Exact formula for `applySobolevAct` on constant Sobolev functions `constWkp hΩ k c`. -/
@[simp]
theorem applySobolevAct_constWkp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (σ : ℝ → ℝ) (c : ℝ) :
    applySobolevAct k σ (constWkp hΩ k c) = constWkp hΩ k (σ c) :=
  applySobolevAct_eq_of_isSobolevActValue (isSobolevActValue_constWkp hΩ k σ c)

/-- Shallow neural operator with `n` neurons from `X = TauCeti.Wkp volume Ω 2 s` to
`Y = TauCeti.Wkp volume Ω 2 s'`: `O(u) = ∑ i : Fin n, A i (σ (W i u + B i))`. -/
@[ext]
structure ShallowNeuralOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s s' n : ℕ) where
  /-- Input linear operators `W_i ∈ L(X, Y)`. -/
  inOp : Fin n → TauCeti.Wkp volume Ω 2 s →L[ℝ] TauCeti.Wkp volume Ω 2 s'
  /-- Hidden bias functions `B_i ∈ Y`. -/
  bias : Fin n → TauCeti.Wkp volume Ω 2 s'
  /-- Output linear operators `A_i ∈ L(Y, Y)`. -/
  outOp : Fin n → TauCeti.Wkp volume Ω 2 s' →L[ℝ] TauCeti.Wkp volume Ω 2 s'

namespace ShallowNeuralOp

variable {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Evaluation `O(u) = ∑ i, A_i (σ(W_i u + B_i))` of a `ShallowNeuralOp` with scalar activation
`σ : ℝ → ℝ` on `u ∈ TauCeti.Wkp volume Ω 2 s`. -/
noncomputable def eval (O : ShallowNeuralOp Ω s s' n) (σ : ℝ → ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) : TauCeti.Wkp volume Ω 2 s' :=
  ∑ i : Fin n, O.outOp i (applySobolevAct s' σ (O.inOp i u + O.bias i))

theorem eval_def (O : ShallowNeuralOp Ω s s' n) (σ : ℝ → ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) :
    O.eval σ u = ∑ i : Fin n, O.outOp i (applySobolevAct s' σ (O.inOp i u + O.bias i)) := by
  unfold eval
  rfl

@[simp]
theorem eval_zero_neurons (O : ShallowNeuralOp Ω s s' 0) (σ : ℝ → ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) :
    O.eval σ u = 0 := by
  simp [eval_def]

/-- Concatenating two `ShallowNeuralOp`s of widths `m` and `n` yields a `ShallowNeuralOp` of width
`m + n` whose evaluation is the pointwise sum of evaluations. -/
noncomputable def append {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) : ShallowNeuralOp Ω s s' (m + n) where
  inOp := Fin.addCases O₁.inOp O₂.inOp
  bias := Fin.addCases O₁.bias O₂.bias
  outOp := Fin.addCases O₁.outOp O₂.outOp

@[simp]
theorem append_inOp_castAdd {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) (i : Fin m) :
    (O₁.append O₂).inOp (Fin.castAdd n i) = O₁.inOp i := by
  unfold append
  dsimp only
  exact Fin.addCases_left i

@[simp]
theorem append_inOp_natAdd {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) (i : Fin n) :
    (O₁.append O₂).inOp (Fin.natAdd m i) = O₂.inOp i := by
  unfold append
  dsimp only
  exact Fin.addCases_right i

@[simp]
theorem append_bias_castAdd {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) (i : Fin m) :
    (O₁.append O₂).bias (Fin.castAdd n i) = O₁.bias i := by
  unfold append
  dsimp only
  exact Fin.addCases_left i

@[simp]
theorem append_bias_natAdd {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) (i : Fin n) :
    (O₁.append O₂).bias (Fin.natAdd m i) = O₂.bias i := by
  unfold append
  dsimp only
  exact Fin.addCases_right i

@[simp]
theorem append_outOp_castAdd {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) (i : Fin m) :
    (O₁.append O₂).outOp (Fin.castAdd n i) = O₁.outOp i := by
  unfold append
  dsimp only
  exact Fin.addCases_left i

@[simp]
theorem append_outOp_natAdd {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) (i : Fin n) :
    (O₁.append O₂).outOp (Fin.natAdd m i) = O₂.outOp i := by
  unfold append
  dsimp only
  exact Fin.addCases_right i

@[simp]
theorem eval_append {m n : ℕ} (O₁ : ShallowNeuralOp Ω s s' m)
    (O₂ : ShallowNeuralOp Ω s s' n) (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s) :
    (O₁.append O₂).eval σ u = O₁.eval σ u + O₂.eval σ u := by
  simp only [eval_def, Fin.sum_univ_add, append_outOp_castAdd, append_inOp_castAdd,
    append_bias_castAdd, append_outOp_natAdd, append_inOp_natAdd, append_bias_natAdd]

/-- Scaling the output linear operators `outOp` scales the evaluated operator linearly. -/
noncomputable def smulOut (c : ℝ) (O : ShallowNeuralOp Ω s s' n) :
    ShallowNeuralOp Ω s s' n where
  inOp := O.inOp
  bias := O.bias
  outOp := fun i ↦ c • O.outOp i

@[simp]
theorem smulOut_inOp (c : ℝ) (O : ShallowNeuralOp Ω s s' n) (i : Fin n) :
    (O.smulOut c).inOp i = O.inOp i := by
  unfold smulOut
  rfl

@[simp]
theorem smulOut_bias (c : ℝ) (O : ShallowNeuralOp Ω s s' n) (i : Fin n) :
    (O.smulOut c).bias i = O.bias i := by
  unfold smulOut
  rfl

@[simp]
theorem smulOut_outOp (c : ℝ) (O : ShallowNeuralOp Ω s s' n) (i : Fin n) :
    (O.smulOut c).outOp i = c • O.outOp i := by
  unfold smulOut
  rfl

@[simp]
theorem eval_smulOut (c : ℝ) (O : ShallowNeuralOp Ω s s' n) (σ : ℝ → ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) :
    (O.smulOut c).eval σ u = c • O.eval σ u := by
  simp only [eval_def, smulOut_outOp, smulOut_inOp, smulOut_bias, smul_apply, Finset.smul_sum]

/-- Predicate expressing that `O : ShallowNeuralOp Ω s s' n` induces a well-defined Sobolev
pre-activation `W_i u + B_i` whose pointwise activation `σ ∘ (W_i u + B_i)` belongs to
`TauCeti.Wkp volume Ω 2 s'` for every `u ∈ C` and neuron `i`. -/
def AdmissibleOn (O : ShallowNeuralOp Ω s s' n) (σ : ℝ → ℝ)
    (C : Set (TauCeti.Wkp volume Ω 2 s)) : Prop :=
  ∀ u ∈ C, ∀ i : Fin n,
    ∃ w : TauCeti.Wkp volume Ω 2 s', IsSobolevActValue s' σ (O.inOp i u + O.bias i) w

theorem admissibleOn_iff (O : ShallowNeuralOp Ω s s' n) (σ : ℝ → ℝ)
    (C : Set (TauCeti.Wkp volume Ω 2 s)) :
    O.AdmissibleOn σ C ↔ ∀ u ∈ C, ∀ i : Fin n,
      ∃ w : TauCeti.Wkp volume Ω 2 s', IsSobolevActValue s' σ (O.inOp i u + O.bias i) w := by
  unfold AdmissibleOn
  rfl

theorem admissibleOn_append {m n : ℕ} {O₁ : ShallowNeuralOp Ω s s' m}
    {O₂ : ShallowNeuralOp Ω s s' n} {σ : ℝ → ℝ} {C : Set (TauCeti.Wkp volume Ω 2 s)}
    (h₁ : O₁.AdmissibleOn σ C) (h₂ : O₂.AdmissibleOn σ C) :
    (O₁.append O₂).AdmissibleOn σ C := by
  intro u hu i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simpa only [append_inOp_castAdd, append_bias_castAdd] using h₁ u hu i₁
  · simpa only [append_inOp_natAdd, append_bias_natAdd] using h₂ u hu i₂

end ShallowNeuralOp

/-- Product Sobolev space `Y^n` with `L²`-product norm. -/
abbrev WkpProd {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s n : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin n ↦ TauCeti.Wkp volume Ω 2 s)

/-- Block linear operator `W ∈ L(Y^n, Y^m)` built from component continuous linear operators
`W_{ij} ∈ L(Y, Y)` via `[W h]_i = ∑ j, W_{ij} h_j`. -/
noncomputable def blockLinearOp {d s n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Fin m → Fin n → TauCeti.Wkp volume Ω 2 s →L[ℝ] TauCeti.Wkp volume Ω 2 s) :
    WkpProd Ω s n →L[ℝ] WkpProd Ω s m :=
  let eOut := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ TauCeti.Wkp volume Ω 2 s)
  let eIn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ TauCeti.Wkp volume Ω 2 s)
  let rowCLM (i : Fin m) :
      (Fin n → TauCeti.Wkp volume Ω 2 s) →L[ℝ] TauCeti.Wkp volume Ω 2 s :=
    ∑ j : Fin n, (W i j).comp (ContinuousLinearMap.proj j)
  eOut.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi rowCLM).comp eIn.toContinuousLinearMap)

@[simp]
theorem blockLinearOp_apply {d s n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (W : Fin m → Fin n → TauCeti.Wkp volume Ω 2 s →L[ℝ] TauCeti.Wkp volume Ω 2 s)
    (h : WkpProd Ω s n) (i : Fin m) :
    blockLinearOp W h i = ∑ j : Fin n, W i j (h j) := by
  unfold blockLinearOp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
    PiLp.continuousLinearEquiv_apply, Finset.sum_apply, FunLike.coe_sum,
    ContinuousLinearMap.proj_apply]

/-- Canonical coordinate inclusion of the `j`-th Sobolev copy into `WkpProd Ω s n`. -/
noncomputable def wkpProdSingle {d s n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin n) :
    TauCeti.Wkp volume Ω 2 s →L[ℝ] WkpProd Ω s n :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun k : Fin n ↦ if k = j then v else 0)
      map_add' := fun u v ↦ by
        ext k
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext k
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun v ↦ by
      have hsq : ‖WithLp.toLp 2 (fun k : Fin n ↦ if k = j then v else 0)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [hk]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hle : ‖WithLp.toLp 2 (fun k : Fin n ↦ if k = j then v else 0)‖ ≤ ‖v‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun k : Fin n ↦ if k = j then v else 0)),
          norm_nonneg v]
      simpa [one_mul] using hle)

@[simp]
theorem wkpProdSingle_apply {d s n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (j : Fin n) (v : TauCeti.Wkp volume Ω 2 s) (k : Fin n) :
    wkpProdSingle (Ω := Ω) (s := s) (n := n) j v k = if k = j then v else 0 := by
  unfold wkpProdSingle
  rfl

/-- Extract the `(i, j)` component operator `Y →L[ℝ] Y` from any
`T : WkpProd Ω s n →L[ℝ] WkpProd Ω s m`. -/
noncomputable def toBlockOperators {d s n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : WkpProd Ω s n →L[ℝ] WkpProd Ω s m) (i : Fin m) (j : Fin n) :
    TauCeti.Wkp volume Ω 2 s →L[ℝ] TauCeti.Wkp volume Ω 2 s :=
  (PiLp.proj 2 (fun _ : Fin m ↦ TauCeti.Wkp volume Ω 2 s) i).comp
    (T.comp (wkpProdSingle (Ω := Ω) (s := s) (n := n) j))

@[simp]
theorem toBlockOperators_apply {d s n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : WkpProd Ω s n →L[ℝ] WkpProd Ω s m) (i : Fin m) (j : Fin n)
    (v : TauCeti.Wkp volume Ω 2 s) :
    toBlockOperators T i j v = T (wkpProdSingle (Ω := Ω) (s := s) (n := n) j v) i := by
  unfold toBlockOperators
  rfl

@[simp]
theorem blockLinearOp_toBlockOperators {d s n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : WkpProd Ω s n →L[ℝ] WkpProd Ω s m) :
    blockLinearOp (toBlockOperators T) = T := by
  refine ContinuousLinearMap.ext fun h ↦ PiLp.ext fun i ↦ ?_
  rw [blockLinearOp_apply]
  have hdecomp : h = ∑ j : Fin n, wkpProdSingle (Ω := Ω) (s := s) (n := n) j (h j) := by
    refine PiLp.ext fun k ↦ ?_
    have hsum_k : ∀ s' : Finset (Fin n),
        (∑ j ∈ s', wkpProdSingle (Ω := Ω) (s := s) (n := n) j (h j)) k =
          ∑ j ∈ s', wkpProdSingle (Ω := Ω) (s := s) (n := n) j (h j) k := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
    rw [hsum_k Finset.univ]
    simp only [wkpProdSingle_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [hdecomp, map_sum]
  have hsum_i : ∀ s' : Finset (Fin n),
      (∑ j ∈ s', T (wkpProdSingle (Ω := Ω) (s := s) (n := n) j (h j))) i =
        ∑ j ∈ s', T (wkpProdSingle (Ω := Ω) (s := s) (n := n) j (h j)) i := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum_i Finset.univ]
  simp only [toBlockOperators_apply]

/-- Hidden layer data for a deep neural operator of constant hidden width `n` from `Y^n` to `Y^n`.
-/
@[ext]
structure DeepHiddenLayer {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s' n : ℕ) where
  /-- Layer linear operator `W^ℓ ∈ L(Y^n, Y^n)`. -/
  linOp : WkpProd Ω s' n →L[ℝ] WkpProd Ω s' n
  /-- Layer bias `B^ℓ ∈ Y^n`. -/
  bias : WkpProd Ω s' n

/-- Deep neural operator with `L` hidden layers of constant width `n` mapping `X = W^{s,2}(Ω)` to
`Y = W^{s',2}(Ω)`. -/
@[ext]
structure DeepNeuralOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s s' n : ℕ) where
  /-- First-layer linear operator `W^1 ∈ L(X, Y^n)`. -/
  firstOp : TauCeti.Wkp volume Ω 2 s →L[ℝ] WkpProd Ω s' n
  /-- First-layer bias `B^1 ∈ Y^n`. -/
  firstBias : WkpProd Ω s' n
  /-- Remaining `L - 1` hidden layers `ℓ = 2, ..., L`. -/
  hiddenLayers : List (DeepHiddenLayer Ω s' n)
  /-- Readout linear operator `W^{L+1} ∈ L(Y^n, Y)`. -/
  outOp : WkpProd Ω s' n →L[ℝ] TauCeti.Wkp volume Ω 2 s'

namespace DeepNeuralOp

/-- Coordinatewise activation on `WkpProd Ω s' n`. -/
noncomputable def actProd {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (σ : ℝ → ℝ) (v : WkpProd Ω s' n) : WkpProd Ω s' n :=
  WithLp.toLp 2 (fun i : Fin n ↦ applySobolevAct s' σ (v i))

@[simp]
theorem actProd_apply {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (σ : ℝ → ℝ) (v : WkpProd Ω s' n) (i : Fin n) :
    actProd σ v i = applySobolevAct s' σ (v i) := by
  unfold actProd
  rfl

/-- Evaluate a `DeepNeuralOp` on `u ∈ TauCeti.Wkp volume Ω 2 s` with activation `σ`. -/
noncomputable def eval {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (D : DeepNeuralOp Ω s s' n) (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s) :
    TauCeti.Wkp volume Ω 2 s' :=
  let h₁ : WkpProd Ω s' n := actProd σ (D.firstOp u + D.firstBias)
  let hL : WkpProd Ω s' n :=
    D.hiddenLayers.foldl (fun h layer ↦ actProd σ (layer.linOp h + layer.bias)) h₁
  D.outOp hL

theorem eval_def {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (D : DeepNeuralOp Ω s s' n) (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s) :
    D.eval σ u =
      D.outOp (D.hiddenLayers.foldl (fun h layer ↦ actProd σ (layer.linOp h + layer.bias))
        (actProd σ (D.firstOp u + D.firstBias))) := by
  unfold eval
  rfl

/-- Hidden state trajectory `(h^1, ..., h^L)` of a `DeepNeuralOp`. -/
noncomputable def hiddenStateList {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (D : DeepNeuralOp Ω s s' n) (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s) :
    List (WkpProd Ω s' n) :=
  let h₁ : WkpProd Ω s' n := actProd σ (D.firstOp u + D.firstBias)
  D.hiddenLayers.scanl (fun h layer ↦ actProd σ (layer.linOp h + layer.bias)) h₁

@[simp]
theorem hiddenStateList_length {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (D : DeepNeuralOp Ω s s' n) (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s) :
    (D.hiddenStateList σ u).length = D.hiddenLayers.length + 1 := by
  unfold hiddenStateList
  exact List.length_scanl ..

theorem hiddenStateList_getLast {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (D : DeepNeuralOp Ω s s' n) (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s) :
    D.outOp ((D.hiddenStateList σ u).getLast (by
      intro hemp
      have hlen : (D.hiddenStateList σ u).length = 0 := by simp [hemp]
      rw [hiddenStateList_length] at hlen
      omega)) = D.eval σ u := by
  simp only [hiddenStateList, List.getLast_scanl, eval_def]

end DeepNeuralOp

/-- Inductive hidden-layer chain with variable neuron widths `[n_1, ..., n_L]` starting from width
`n_1` and ending at width `n_L`. -/
inductive DeepLayerChain {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s' : ℕ) :
    ℕ → List ℕ → ℕ → Type _
  | nil (n : ℕ) : DeepLayerChain Ω s' n [] n
  | cons {n₁ n₂ nL : ℕ} {rest : List ℕ}
      (linOp : WkpProd Ω s' n₁ →L[ℝ] WkpProd Ω s' n₂)
      (bias : WkpProd Ω s' n₂)
      (tail : DeepLayerChain Ω s' n₂ rest nL) :
      DeepLayerChain Ω s' n₁ (n₂ :: rest) nL

/-- Evaluate a variable-width `DeepLayerChain` from an initial hidden state `h₁ : WkpProd Ω s' n₁`.
-/
noncomputable def DeepLayerChain.eval {d s' : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (σ : ℝ → ℝ) :
    ∀ {n₁ nL : ℕ} {widths : List ℕ},
      DeepLayerChain Ω s' n₁ widths nL → WkpProd Ω s' n₁ → WkpProd Ω s' nL
  | _, _, _, .nil _, h => h
  | _, _, _, .cons linOp bias tail, h =>
      tail.eval σ (DeepNeuralOp.actProd σ (linOp h + bias))

@[simp]
theorem DeepLayerChain.eval_nil {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (σ : ℝ → ℝ) (h : WkpProd Ω s' n) :
    (DeepLayerChain.nil (Ω := Ω) (s' := s') n).eval σ h = h := by
  rfl

@[simp]
theorem DeepLayerChain.eval_cons {d s' n₁ n₂ nL : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {rest : List ℕ} (linOp : WkpProd Ω s' n₁ →L[ℝ] WkpProd Ω s' n₂) (bias : WkpProd Ω s' n₂)
    (tail : DeepLayerChain Ω s' n₂ rest nL) (σ : ℝ → ℝ) (h : WkpProd Ω s' n₁) :
    (DeepLayerChain.cons linOp bias tail).eval σ h =
      tail.eval σ (DeepNeuralOp.actProd σ (linOp h + bias)) := by
  rfl

/-- Variable-width deep neural operator from `X = W^{s,2}(Ω)` to `Y = W^{s',2}(Ω)` with hidden
neuron widths `n₁ :: rest` and final readout width `n_{L+1} = 1`. -/
structure DeepNeuralOpVar {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s s' n₁ nL : ℕ)
    (rest : List ℕ) where
  /-- First-layer linear operator `W^1 ∈ L(X, Y^{n₁})`. -/
  firstOp : TauCeti.Wkp volume Ω 2 s →L[ℝ] WkpProd Ω s' n₁
  /-- First-layer bias `B^1 ∈ Y^{n₁}`. -/
  firstBias : WkpProd Ω s' n₁
  /-- Variable-width hidden layers `ℓ = 2, ..., L` with widths `rest` ending at `nL`. -/
  chain : DeepLayerChain Ω s' n₁ rest nL
  /-- Readout linear operator `W^{L+1} ∈ L(Y^{nL}, Y)`. -/
  outOp : WkpProd Ω s' nL →L[ℝ] TauCeti.Wkp volume Ω 2 s'

/-- Evaluate a variable-width `DeepNeuralOpVar` on `u ∈ W^{s,2}(Ω)` with activation `σ`. -/
noncomputable def DeepNeuralOpVar.eval {d s s' n₁ nL : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {rest : List ℕ} (D : DeepNeuralOpVar Ω s s' n₁ nL rest) (σ : ℝ → ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) : TauCeti.Wkp volume Ω 2 s' :=
  D.outOp (D.chain.eval σ (DeepNeuralOp.actProd σ (D.firstOp u + D.firstBias)))

theorem DeepNeuralOpVar.eval_def {d s s' n₁ nL : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {rest : List ℕ} (D : DeepNeuralOpVar Ω s s' n₁ nL rest) (σ : ℝ → ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) :
    D.eval σ u = D.outOp (D.chain.eval σ (DeepNeuralOp.actProd σ (D.firstOp u + D.firstBias))) := by
  unfold DeepNeuralOpVar.eval
  rfl

/-- Convert a list of constant-width `DeepHiddenLayer`s into a `DeepLayerChain`. -/
def DeepHiddenLayer.toChain {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    (layers : List (DeepHiddenLayer Ω s' n)) →
      DeepLayerChain Ω s' n (List.replicate layers.length n) n
  | [] => .nil n
  | l :: ls => .cons l.linOp l.bias (DeepHiddenLayer.toChain ls)

/-- Embed any constant-width `DeepNeuralOp` as a special case of `DeepNeuralOpVar` with all hidden
layer widths equal to `n`. -/
def DeepNeuralOp.toVar {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (D : DeepNeuralOp Ω s s' n) :
    DeepNeuralOpVar Ω s s' n n (List.replicate D.hiddenLayers.length n) where
  firstOp := D.firstOp
  firstBias := D.firstBias
  chain := DeepHiddenLayer.toChain D.hiddenLayers
  outOp := D.outOp

/-- Exact evaluation agreement between `DeepNeuralOp.toVar` and `DeepNeuralOp.eval`. -/
@[simp]
theorem DeepNeuralOp.eval_toVar {d s s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (D : DeepNeuralOp Ω s s' n) (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s) :
    D.toVar.eval σ u = D.eval σ u := by
  have hchain : ∀ (ls : List (DeepHiddenLayer Ω s' n)) (h : WkpProd Ω s' n),
      (DeepHiddenLayer.toChain ls).eval σ h =
        ls.foldl (fun state l ↦ DeepNeuralOp.actProd σ (l.linOp state + l.bias)) h := by
    intro ls
    induction ls with
    | nil => intro h; rfl
    | cons l ls ih => intro h; exact ih _
  rw [DeepNeuralOpVar.eval_def, DeepNeuralOp.eval_def]
  dsimp only [DeepNeuralOp.toVar]
  rw [hchain]

end SobolevOperators

/-! ### 2. GELU Activation Function -/

section GELU

/-- The Gaussian Error Linear Unit (GELU) activation function:
`gelu x = (x / 2) * (1 + erf (x / √2))`. -/
noncomputable def gelu (x : ℝ) : ℝ :=
  (x / 2) * (1 + TauCeti.Real.erf (x / Real.sqrt 2))

theorem gelu_def (x : ℝ) :
    gelu x = (x / 2) * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) := by
  unfold gelu
  rfl

@[simp]
theorem gelu_zero : gelu 0 = 0 := by
  simp [gelu_def]

/-- Exact Gaussian CDF representation: `gelu x = x * Φ(x)` where `Φ = cdf (gaussianReal 0 1)`. -/
theorem gelu_eq_mul_cdf_gaussianReal (x : ℝ) :
    gelu x = x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one, gelu_def]
  ring

/-- `gelu` is differentiable everywhere on `ℝ`. -/
theorem differentiable_gelu : Differentiable ℝ gelu := by
  have hfun : gelu = fun x ↦ (x / 2) * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) :=
    funext gelu_def
  rw [hfun]
  refine (differentiable_id.div_const 2).mul ?_
  refine (differentiable_const 1).add ?_
  exact TauCeti.Real.differentiable_erf.comp (differentiable_id.div_const _)

/-- `gelu` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_gelu : Continuous gelu :=
  differentiable_gelu.continuous

/-- Strict positivity of `gelu` on `(0, ∞)`. -/
theorem gelu_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x := by
  rw [gelu_eq_mul_cdf_gaussianReal]
  exact mul_pos hx (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)

/-- Gaussian tail bound `1 + erf(x / √2) ≤ √2 * exp(-x²/4)` for `x ≤ 0`. -/
private theorem one_add_erf_le_exp_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    0 ≤ 1 + TauCeti.Real.erf (x / Real.sqrt 2) ∧
      1 + TauCeti.Real.erf (x / Real.sqrt 2) ≤ Real.sqrt 2 * Real.exp (-(x ^ 2 / 4)) := by
  have hnonneg : 0 ≤ 1 + TauCeti.Real.erf (x / Real.sqrt 2) := by
    linarith [TauCeti.Real.neg_one_lt_erf (x / Real.sqrt 2)]
  refine ⟨hnonneg, ?_⟩
  set a : ℝ := -x / Real.sqrt 2
  have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hx) (Real.sqrt_nonneg 2)
  have hint1_all : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi a) :=
    hint1_all.integrableOn
  have herf_eq : 1 + TauCeti.Real.erf (x / Real.sqrt 2) =
      2 / Real.sqrt Real.pi * ∫ t in Ioi a, Real.exp (-t ^ 2) := by
    have h1 : TauCeti.Real.erf (x / Real.sqrt 2) = -TauCeti.Real.erf a := by
      rw [show x / Real.sqrt 2 = -a by dsimp [a]; ring, TauCeti.Real.erf_neg]
    have hgauss : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    have hsplit : (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2)) =
        (∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) + ∫ t in Ioi a, Real.exp (-t ^ 2) := by
      rw [intervalIntegral.integral_of_le ha, ← setIntegral_union
        (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint1_all.integrableOn hint1_all.integrableOn, Set.Ioc_union_Ioi_eq_Ioi ha]
    have hpi_pos : 0 < Real.sqrt Real.pi := by positivity
    rw [h1, TauCeti.Real.erf_def]
    have hsub : (∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) =
        Real.sqrt Real.pi / 2 - ∫ t in Ioi a, Real.exp (-t ^ 2) := by
      linarith [hgauss, hsplit]
    rw [hsub, mul_sub]
    have hcancel : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by
      field_simp [hpi_pos.ne']
    linarith
  have hint_half_all : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) volume := by
    simpa [neg_div, div_eq_inv_mul] using
      integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a ^ 2 / 2) * Real.exp (-t ^ 2 / 2))
      (Ioi a) :=
    hint_half_all.integrableOn.const_mul (Real.exp (-a ^ 2 / 2))
  have hle_pt : ∀ t ∈ Ioi a,
      Real.exp (-t ^ 2) ≤ Real.exp (-a ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := fun t ht ↦ by
    have hta : a ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [mem_Ioi.mp ht]) (mem_Ioi.mp ht).le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmono1 := setIntegral_mono_on hint1 hint2 measurableSet_Ioi hle_pt
  have hmono2 : ∫ t in Ioi a, Real.exp (-a ^ 2 / 2) * Real.exp (-t ^ 2 / 2) ≤
      Real.exp (-a ^ 2 / 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint_half_all.integrableOn
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) ?_) (Real.exp_pos _).le
    exact MeasureTheory.ae_subset.mpr (by
      have hsub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty])
  have hgauss_half : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) =
      Real.sqrt (Real.pi / (1 / 2)) / 2 := by
    have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
    simpa [neg_div, div_eq_inv_mul] using hg
  have hpi2 : Real.sqrt (Real.pi / (1 / 2)) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_mul (by norm_num)]
  have hexp_eq : Real.exp (-a ^ 2 / 2) = Real.exp (-(x ^ 2 / 4)) := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    congr 1
    ring
  rw [herf_eq]
  have htail : ∫ t in Ioi a, Real.exp (-t ^ 2) ≤
      Real.exp (-(x ^ 2 / 4)) * (Real.sqrt 2 * Real.sqrt Real.pi / 2) := by
    calc ∫ t in Ioi a, Real.exp (-t ^ 2)
        ≤ ∫ t in Ioi a, Real.exp (-a ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := hmono1
      _ ≤ Real.exp (-a ^ 2 / 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) := hmono2
      _ = Real.exp (-(x ^ 2 / 4)) * (Real.sqrt 2 * Real.sqrt Real.pi / 2) := by
          rw [hgauss_half, hpi2, hexp_eq]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  calc 2 / Real.sqrt Real.pi * ∫ t in Ioi a, Real.exp (-t ^ 2)
      ≤ 2 / Real.sqrt Real.pi *
          (Real.exp (-(x ^ 2 / 4)) * (Real.sqrt 2 * Real.sqrt Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = Real.sqrt 2 * Real.exp (-(x ^ 2 / 4)) := by
        field_simp [hpi_ne]

/-- Asymptotic decay of `gelu` at `-∞`: `gelu x → 0` as `x → -∞`. -/
theorem tendsto_gelu_atBot : Tendsto gelu atBot (𝓝 0) := by
  have herr : ∀ᶠ x : ℝ in atBot,
      ‖gelu x‖ ≤ ((-x) * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2)) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    obtain ⟨h0, hle⟩ := one_add_erf_le_exp_of_nonpos hx
    rw [Real.norm_eq_abs, gelu_def, abs_mul, abs_div, abs_of_nonneg h0,
      abs_of_nonpos hx, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsqrt2 : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      linarith
    have hmul_eq : (-x) / 2 * (Real.sqrt 2 * Real.exp (-(x ^ 2 / 4))) =
        (-x) * (Real.sqrt 2 / 2) * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2) := by
      have hexp : -(x ^ 2 / 4) = -(1 / 4 : ℝ) * (-x) ^ 2 := by ring
      rw [hexp]
      ring
    calc (-x) / 2 * (1 + TauCeti.Real.erf (x / Real.sqrt 2))
        ≤ (-x) / 2 * (Real.sqrt 2 * Real.exp (-(x ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
      _ = (-x) * (Real.sqrt 2 / 2) * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2) := hmul_eq
      _ ≤ (-x) * 1 * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt2 (neg_nonneg.mpr hx)) (Real.exp_pos _).le
      _ = (-x) * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2) := by ring
  have hdec : Tendsto (fun x : ℝ ↦ (-x) * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2)) atBot (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ t ^ 1 * Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hev : ∀ᶠ x : ℝ in atBot,
        (-x) * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2) ≤ (-x) * Real.exp (-(-x)) := by
      filter_upwards [eventually_le_atBot (-4 : ℝ)] with x hx
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
      nlinarith
    have hpos : ∀ᶠ x : ℝ in atBot,
        0 ≤ (-x) * Real.exp (-(1 / 4 : ℝ) * (-x) ^ 2) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hcomp : Tendsto (fun x : ℝ ↦ (-x) * Real.exp (-(-x))) atBot (𝓝 0) := by
      simpa only [Function.comp_def, pow_one] using h2.comp tendsto_neg_atBot_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp hpos hev
  exact squeeze_zero_norm' herr hdec

/-- Linear asymptote of `gelu` at `+∞`: `gelu x - x → 0` as `x → +∞`. -/
theorem tendsto_gelu_sub_atTop : Tendsto (fun x ↦ gelu x - x) atTop (𝓝 0) := by
  have hident : (fun x : ℝ ↦ gelu x - x) = fun x ↦ gelu (-x) := by
    ext x
    rw [gelu_def, gelu_def, neg_div, neg_div, TauCeti.Real.erf_neg]
    ring
  rw [hident]
  exact tendsto_gelu_atBot.comp tendsto_neg_atTop_atBot

/-- `gelu` is not a polynomial function (`¬ NeuralNetwork.IsPolynomialFun gelu`). -/
theorem not_isPolynomialFun_gelu : ¬ NeuralNetwork.IsPolynomialFun gelu := by
  intro ⟨p, hp⟩
  have hzero_lim : Tendsto (fun x : ℝ ↦ p.eval x) atBot (𝓝 0) := by
    simpa [hp] using tendsto_gelu_atBot
  have hp0 : p = 0 := by
    by_contra hpne
    by_cases h0 : p.natDegree = 0
    · have hc_eq : (fun x : ℝ ↦ p.eval x) = fun _ ↦ p.coeff 0 := funext fun x ↦ by
        nth_rw 1 [Polynomial.eq_C_of_natDegree_eq_zero h0]
        rw [Polynomial.eval_C]
      rw [hc_eq] at hzero_lim
      have hc : p.coeff 0 = 0 := tendsto_const_nhds_iff.mp hzero_lim
      exact hpne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])
    · have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero h0
      have habs : Tendsto (fun x : ℝ ↦ |p.eval x|) atBot atTop :=
        p.abs_tendsto_atBot (Polynomial.natDegree_pos_iff_degree_pos.mp hpos)
      have habs0 : Tendsto (fun x : ℝ ↦ |p.eval x|) atBot (𝓝 |0|) :=
        hzero_lim.abs
      rw [abs_zero] at habs0
      exact not_tendsto_nhds_of_tendsto_atTop habs 0 habs0
  have h1 : p.eval 1 = gelu 1 := hp 1
  rw [hp0, Polynomial.eval_zero] at h1
  exact (gelu_pos_of_pos zero_lt_one).ne h1

end GELU

end Papers.arxiv_2310_19809
