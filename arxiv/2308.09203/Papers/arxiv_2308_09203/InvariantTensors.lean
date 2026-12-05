module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09203.HaarAndFrames
public import Papers.arxiv_2308_09203.HermitianStructures
public import Papers.arxiv_2308_09203.InvariantHermitian
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Invariant Mixed Tensor Fields and Frame Bases

Formalization under standard Lean axioms of genuine smooth mixed `(m, n; p, q)`-tensor bundle
sections `MixedTensorField E M m n p q` on complex manifolds, functorial pullback along
biholomorphic local diffeomorphisms, left- and right-invariance on complex Lie groups, and the
left- and right-invariant elementary frame tensor bases `leftFrameTensorBasis` and
`rightFrameTensorBasis` (with dual slot extractors) on simply connected complex almost Abelian Lie
groups `SimpConnAlmostAbelian ℵ`. Corollary 3.5, Proposition 3.6, and the `(0, 1; 0, 1)`-tensor
equivalence with `SesquilinearFormSection` are formalized in
`Papers.«arxiv-2308.09203».InvariantTensorClassification`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 3 Part 3 (`project_B-AMS.tex`, lines 439–466):
* Mixed `(m, n; p, q)`-tensor bundle $TG^{(m,n)} \otimes \overline{TG^{(p,q)}}$ and invariant
  elementary frame tensors (`leftFrameTensorBasis` and `rightFrameTensorBasis`).
-/

public section

open Bundle ContinuousLinearMap FiberBundle Function Manifold
open scoped ComplexConjugate ContDiff Manifold Matrix Topology TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

/-! ### 1. Smooth mixed `(m, n; p, q)`-tensor bundle sections on complex manifolds -/

/-- Slot index type for mixed `(m, n; p, q)`-tensors: `m` holomorphic covector arguments,
`p` antiholomorphic covector arguments, `n` holomorphic vector arguments, and `q` antiholomorphic
vector arguments. -/
abbrev TensorSlotIdx (m p n q : ℕ) : Type := Fin m ⊕ Fin p ⊕ Fin n ⊕ Fin q

/-- Fiberwise input space for slot `s : TensorSlotIdx m p n q` over `x : M`: real covectors
`TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ` on the first `m + p` slots and real tangent vectors
`TangentSpace 𝓘(ℝ, E) x` on the last `n + q` slots. -/
abbrev TensorSlotSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (m p n q : ℕ) (x : M) (s : TensorSlotIdx m p n q) : Type _ :=
  s.casesOn (fun _ ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (fun s' ↦ s'.casesOn (fun _ ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
      (fun s'' ↦ s''.casesOn (fun _ ↦ TangentSpace 𝓘(ℝ, E) x)
        (fun _ ↦ TangentSpace 𝓘(ℝ, E) x)))

/-- Model-fiber input space for slot `s : TensorSlotIdx m p n q`. -/
abbrev TensorModelSlotSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m p n q : ℕ) (s : TensorSlotIdx m p n q) : Type _ :=
  s.casesOn (fun _ ↦ E →L[ℝ] ℝ)
    (fun s' ↦ s'.casesOn (fun _ ↦ E →L[ℝ] ℝ)
      (fun s'' ↦ s''.casesOn (fun _ ↦ E) (fun _ ↦ E)))

section SlotSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[reducible] instance instNormedAddCommGroupTensorModelSlotSpace {m p n q : ℕ}
    (s : TensorSlotIdx m p n q) : NormedAddCommGroup (TensorModelSlotSpace E m p n q s) :=
  s.casesOn (fun _ ↦ inferInstance) fun s' ↦ s'.casesOn (fun _ ↦ inferInstance)
    fun s'' ↦ s''.casesOn (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

@[reducible] instance instNormedSpaceTensorModelSlotSpace {m p n q : ℕ}
    (s : TensorSlotIdx m p n q) : NormedSpace ℝ (TensorModelSlotSpace E m p n q s) :=
  s.casesOn (fun _ ↦ inferInstance) fun s' ↦ s'.casesOn (fun _ ↦ inferInstance)
    fun s'' ↦ s''.casesOn (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

@[reducible] instance instTopologicalSpaceTensorSlotSpace {m p n q : ℕ} (x : M)
    (s : TensorSlotIdx m p n q) : TopologicalSpace (TensorSlotSpace E M m p n q x s) :=
  s.casesOn (fun _ ↦ inferInstance) fun s' ↦ s'.casesOn (fun _ ↦ inferInstance)
    fun s'' ↦ s''.casesOn (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

@[reducible] instance instAddCommGroupTensorSlotSpace {m p n q : ℕ} (x : M)
    (s : TensorSlotIdx m p n q) : AddCommGroup (TensorSlotSpace E M m p n q x s) :=
  s.casesOn (fun _ ↦ inferInstance) fun s' ↦ s'.casesOn (fun _ ↦ inferInstance)
    fun s'' ↦ s''.casesOn (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

@[reducible] instance instModuleRealTensorSlotSpace {m p n q : ℕ} (x : M)
    (s : TensorSlotIdx m p n q) : Module ℝ (TensorSlotSpace E M m p n q x s) :=
  s.casesOn (fun _ ↦ inferInstance) fun s' ↦ s'.casesOn (fun _ ↦ inferInstance)
    fun s'' ↦ s''.casesOn (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

/-- Dual action of the canonical complex structure $J_x^*$ on real covectors:
$(J_x^* \alpha)(v) = \alpha(J_x v)$. -/
def dualAlmostComplex (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  α.comp ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x)

/-- Definitional unfolding of `dualAlmostComplex`. -/
theorem dualAlmostComplex_def (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    dualAlmostComplex x α =
      α.comp ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) := by
  rfl

@[simp, grind =] theorem dualAlmostComplex_apply (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    dualAlmostComplex x α v =
      α (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by rfl

@[simp] theorem dualAlmostComplex_dualAlmostComplex (x : M)
    (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) : dualAlmostComplex x (dualAlmostComplex x α) = -α := by
  ext v; simp [(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).apply_apply]

/-- Trivialization transfer map from `TensorModelSlotSpace E m p n q s` to
`TensorSlotSpace E M m p n q y s` in the tangent trivialization centered at `x₀`. -/
def slotTrivMap {m p n q : ℕ} (x₀ y : M) (s : TensorSlotIdx m p n q) :
    TensorModelSlotSpace E m p n q s →L[ℝ] TensorSlotSpace E M m p n q y s :=
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  s.casesOn
    (motive := fun s ↦ TensorModelSlotSpace E m p n q s →L[ℝ] TensorSlotSpace E M m p n q y s)
    (fun _ ↦ (e.continuousLinearMapAt ℝ y).precomp ℝ)
    (fun s' ↦ s'.casesOn (fun _ ↦ (e.continuousLinearMapAt ℝ y).precomp ℝ)
      (fun s'' ↦ s''.casesOn (fun _ ↦ e.symmL ℝ y) (fun _ ↦ e.symmL ℝ y)))

theorem slotTrivMap_inl {m p n q : ℕ} (x₀ y : M) (i : Fin m) (α₀ : E →L[ℝ] ℝ) :
    slotTrivMap (m := m) (p := p) (n := n) (q := q) x₀ y (Sum.inl i) α₀ =
      α₀.comp ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ y) := by
  rfl

theorem slotTrivMap_inr_inl {m p n q : ℕ} (x₀ y : M) (k : Fin p) (α₀ : E →L[ℝ] ℝ) :
    slotTrivMap (m := m) (p := p) (n := n) (q := q) x₀ y (Sum.inr (Sum.inl k)) α₀ =
      α₀.comp ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ y) := by
  rfl

theorem slotTrivMap_inr_inr_inl {m p n q : ℕ} (x₀ y : M) (j : Fin n) (v₀ : E) :
    slotTrivMap (m := m) (p := p) (n := n) (q := q) x₀ y (Sum.inr (Sum.inr (Sum.inl j))) v₀ =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y v₀ := by rfl

theorem slotTrivMap_inr_inr_inr {m p n q : ℕ} (x₀ y : M) (ℓ : Fin q) (v₀ : E) :
    slotTrivMap (m := m) (p := p) (n := n) (q := q) x₀ y (Sum.inr (Sum.inr (Sum.inr ℓ))) v₀ =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y v₀ := by rfl

end SlotSetup

/-- Smooth mixed `(m, n; p, q)`-tensor bundle section on a complex manifold `M` with model `E`:
a smooth field of real-multilinear `ℂ`-valued forms on `m` holomorphic covector slots, `p`
antiholomorphic covector slots, `n` holomorphic vector slots, and `q` antiholomorphic vector
slots satisfying the four complex-structure type laws. -/
@[ext]
structure MixedTensorField (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (m n p q : ℕ) where
  /-- Pointwise continuous real-multilinear tensor value at `x : M`. -/
  toFun : ∀ x : M, ContinuousMultilinearMap ℝ (TensorSlotSpace E M m p n q x) ℂ
  /-- `ℂ`-linearity (`+i`) under `dualAlmostComplex` in each `(1, 0)` covector slot. -/
  map_J_holoVec' : ∀ (x : M) (i : Fin m) (arg : ∀ s, TensorSlotSpace E M m p n q x s),
    toFun x (Function.update arg (Sum.inl i) (dualAlmostComplex x (arg (Sum.inl i)))) =
      Complex.I * toFun x arg
  /-- Conjugate-linearity (`-i`) under `dualAlmostComplex` in each `(0, 1)` covector slot. -/
  map_J_antiVec' : ∀ (x : M) (k : Fin p) (arg : ∀ s, TensorSlotSpace E M m p n q x s),
    toFun x (Function.update arg (Sum.inr (Sum.inl k))
        (dualAlmostComplex x (arg (Sum.inr (Sum.inl k))))) =
      -Complex.I * toFun x arg
  /-- `ℂ`-linearity (`+i`) under `J` in each `(1, 0)` vector slot. -/
  map_J_holoCovec' : ∀ (x : M) (j : Fin n) (arg : ∀ s, TensorSlotSpace E M m p n q x s),
    toFun x (Function.update arg (Sum.inr (Sum.inr (Sum.inl j)))
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (arg (Sum.inr (Sum.inr (Sum.inl j)))))) =
      Complex.I * toFun x arg
  /-- Conjugate-linearity (`-i`) under `J` in each `(0, 1)` vector slot. -/
  map_J_antiCovec' : ∀ (x : M) (ℓ : Fin q) (arg : ∀ s, TensorSlotSpace E M m p n q x s),
    toFun x (Function.update arg (Sum.inr (Sum.inr (Sum.inr ℓ)))
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (arg (Sum.inr (Sum.inr (Sum.inr ℓ)))))) =
      -Complex.I * toFun x arg
  /-- `C^∞` smoothness of the trivialized multilinear coordinate map around every `x₀ : M`. -/
  smooth' : ∀ x₀ : M,
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ContinuousMultilinearMap ℝ (TensorModelSlotSpace E m p n q) ℂ) ∞
      (fun y : M ↦ (toFun y).compContinuousLinearMap (slotTrivMap x₀ y)) x₀

section GeneralTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace MixedTensorField

variable {m n p q : ℕ}

/-- Evaluate a `MixedTensorField E M m n p q` at point `x : M` and slot arguments `arg`. -/
def eval (T : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) : ℂ := T.toFun x arg

/-- Definitional unfolding of `MixedTensorField.eval`. -/
theorem eval_def (T : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) : T.eval x arg = T.toFun x arg := by rfl

@[simp, grind =] theorem toFun_apply (T : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) : T.toFun x arg = T.eval x arg := by rfl

theorem ext_eval {T₁ T₂ : MixedTensorField E M m n p q}
    (h : ∀ x arg, T₁.eval x arg = T₂.eval x arg) : T₁ = T₂ := by ext x arg; exact h x arg

@[simp, grind =] theorem eval_J_holoVec (T : MixedTensorField E M m n p q) (x : M) (i : Fin m)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    T.eval x (Function.update arg (Sum.inl i) (dualAlmostComplex x (arg (Sum.inl i)))) =
      Complex.I * T.eval x arg := T.map_J_holoVec' x i arg

@[simp, grind =] theorem eval_J_antiVec (T : MixedTensorField E M m n p q) (x : M) (k : Fin p)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    T.eval x (Function.update arg (Sum.inr (Sum.inl k))
        (dualAlmostComplex x (arg (Sum.inr (Sum.inl k))))) =
      -Complex.I * T.eval x arg := T.map_J_antiVec' x k arg

@[simp, grind =] theorem eval_J_holoCovec (T : MixedTensorField E M m n p q) (x : M) (j : Fin n)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    T.eval x (Function.update arg (Sum.inr (Sum.inr (Sum.inl j)))
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (arg (Sum.inr (Sum.inr (Sum.inl j)))))) =
      Complex.I * T.eval x arg := T.map_J_holoCovec' x j arg

@[simp, grind =] theorem eval_J_antiCovec (T : MixedTensorField E M m n p q) (x : M) (ℓ : Fin q)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    T.eval x (Function.update arg (Sum.inr (Sum.inr (Sum.inr ℓ)))
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (arg (Sum.inr (Sum.inr (Sum.inr ℓ)))))) =
      -Complex.I * T.eval x arg := T.map_J_antiCovec' x ℓ arg

end MixedTensorField

private theorem contMDiffAt_compContinuousLinearMap {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
    {ι : Type*} [Fintype ι] {F G : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {f : M₀ → ContinuousMultilinearMap ℝ G ℂ} {g : ∀ i, M₀ → F i →L[ℝ] G i} {x₀ : M₀}
    (hf : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, ContinuousMultilinearMap ℝ G ℂ) ∞ f x₀)
    (hg : ∀ i, ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, F i →L[ℝ] G i) ∞ (g i) x₀) :
    ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, ContinuousMultilinearMap ℝ F ℂ) ∞
      (fun y ↦ (f y).compContinuousLinearMap (fun i ↦ g i y)) x₀ :=
  (((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ F G ℂ).contDiff
    (n := ∞)).comp_contMDiffAt (contMDiffAt_pi_module_iff.mpr hg)).clm_apply hf

private def slotCoordChange {m p n q : ℕ} (x₀ x₁ y : M) (s : TensorSlotIdx m p n q) :
    TensorModelSlotSpace E m p n q s →L[ℝ] TensorModelSlotSpace E m p n q s :=
  let e₀ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let e₁ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁
  s.casesOn
    (motive := fun s ↦ TensorModelSlotSpace E m p n q s →L[ℝ] TensorModelSlotSpace E m p n q s)
    (fun _ ↦ (e₀.coordChangeL ℝ e₁ y : E →L[ℝ] E).precomp ℝ)
    (fun s' ↦ s'.casesOn (fun _ ↦ (e₀.coordChangeL ℝ e₁ y : E →L[ℝ] E).precomp ℝ)
      (fun s'' ↦ s''.casesOn (fun _ ↦ e₁.coordChangeL ℝ e₀ y) (fun _ ↦ e₁.coordChangeL ℝ e₀ y)))

private theorem slotTrivMap_eq_comp_slotCoordChange {m p n q : ℕ} (x₀ x₁ y : M)
    (hy₀ : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet)
    (hy₁ : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁).baseSet)
    (s : TensorSlotIdx m p n q) :
    slotTrivMap (E := E) (M := M) (m := m) (p := p) (n := n) (q := q) x₁ y s =
      (slotTrivMap (E := E) (M := M) (m := m) (p := p) (n := n) (q := q) x₀ y s).comp
        (slotCoordChange (E := E) (M := M) x₀ x₁ y s) := by
  let e₀ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let e₁ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁
  rcases s with i | k | j | ℓ
  · iterate 1
      ext α₀ v; change α₀ (e₁.continuousLinearMapAt ℝ y v) =
        α₀ (e₀.coordChangeL ℝ e₁ y (e₀.continuousLinearMapAt ℝ y v))
      rw [e₀.coordChangeL_apply e₁ ⟨hy₀, hy₁⟩, ← e₀.symmL_apply (R := ℝ) hy₀,
        e₀.symmL_continuousLinearMapAt (R := ℝ) hy₀,
        e₁.continuousLinearMapAt_apply_of_mem (R := ℝ) hy₁]
  · ext α₀ v; change α₀ (e₁.continuousLinearMapAt ℝ y v) =
        α₀ (e₀.coordChangeL ℝ e₁ y (e₀.continuousLinearMapAt ℝ y v))
    rw [e₀.coordChangeL_apply e₁ ⟨hy₀, hy₁⟩, ← e₀.symmL_apply (R := ℝ) hy₀,
      e₀.symmL_continuousLinearMapAt (R := ℝ) hy₀,
      e₁.continuousLinearMapAt_apply_of_mem (R := ℝ) hy₁]
  · ext v₀; change e₁.symmL ℝ y v₀ = e₀.symmL ℝ y (e₁.coordChangeL ℝ e₀ y v₀)
    rw [e₁.coordChangeL_apply e₀ ⟨hy₁, hy₀⟩,
      ← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hy₀,
      e₀.symmL_continuousLinearMapAt (R := ℝ) hy₀, e₁.symmL_apply (R := ℝ) hy₁]
  · ext v₀; change e₁.symmL ℝ y v₀ = e₀.symmL ℝ y (e₁.coordChangeL ℝ e₀ y v₀)
    rw [e₁.coordChangeL_apply e₀ ⟨hy₁, hy₀⟩,
      ← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hy₀,
      e₀.symmL_continuousLinearMapAt (R := ℝ) hy₀, e₁.symmL_apply (R := ℝ) hy₁]

/-- Chart-overlap smoothness: for any chart center `x₀ : M`, the trivialized coordinate expression
`(T.toFun y).compContinuousLinearMap (slotTrivMap x₀ y)` is `C^∞` at every `y₀` in the base set
of `trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀`. -/
theorem MixedTensorField.contMDiffAt_inChart {m n p q : ℕ}
    (T : MixedTensorField E M m n p q) (x₀ y₀ : M)
    (hy₀ : y₀ ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ContinuousMultilinearMap ℝ (TensorModelSlotSpace E m p n q) ℂ) ∞
      (fun y : M ↦ (T.toFun y).compContinuousLinearMap (slotTrivMap x₀ y)) y₀ := by
  let e₀ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let e₁ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀
  have hy₁ : y₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀
  have hchg₀₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ (e₀.coordChangeL ℝ e₁ y : E →L[ℝ] E)) y₀ := contMDiffAt_coordChangeL hy₀ hy₁
  have hchg₁₀ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ (e₁.coordChangeL ℝ e₀ y : E →L[ℝ] E)) y₀ := contMDiffAt_coordChangeL hy₁ hy₀
  have hslot : ∀ s : TensorSlotIdx m p n q, ContMDiffAt 𝓘(ℝ, E)
      𝓘(ℝ, TensorModelSlotSpace E m p n q s →L[ℝ] TensorModelSlotSpace E m p n q s) ∞
      (fun y ↦ slotCoordChange (E := E) (M := M) y₀ x₀ y s) y₀ := by
    rintro (i | k | j | ℓ); exacts [hchg₁₀.clm_precomp, hchg₁₀.clm_precomp, hchg₀₁, hchg₀₁]
  refine (contMDiffAt_compContinuousLinearMap (T.smooth' y₀) hslot).congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hy₀, e₁.open_baseSet.mem_nhds hy₁] with y hy₀' hy₁'
  ext v; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact congrArg (T.toFun y) (funext fun s ↦
    DFunLike.congr_fun (slotTrivMap_eq_comp_slotCoordChange y₀ x₀ y hy₁' hy₀' s) (v s))

namespace MixedTensorField

variable {m n p q : ℕ}

instance instZero : Zero (MixedTensorField E M m n p q) where
  zero :=
    { toFun := fun _ ↦ 0
      map_J_holoVec' := fun _ _ _ ↦ by simp
      map_J_antiVec' := fun _ _ _ ↦ by simp
      map_J_holoCovec' := fun _ _ _ ↦ by simp
      map_J_antiCovec' := fun _ _ _ ↦ by simp
      smooth' := fun x₀ ↦ (contMDiffAt_const (c := (0 : ContinuousMultilinearMap ℝ
        (TensorModelSlotSpace E m p n q) ℂ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by ext _; simp) }

instance instAdd : Add (MixedTensorField E M m n p q) where
  add T₁ T₂ :=
    { toFun := fun x ↦ T₁.toFun x + T₂.toFun x
      map_J_holoVec' := fun _ _ _ ↦ by
        simp only [add_apply, T₁.map_J_holoVec', T₂.map_J_holoVec']; ring
      map_J_antiVec' := fun _ _ _ ↦ by
        simp only [add_apply, T₁.map_J_antiVec', T₂.map_J_antiVec']; ring
      map_J_holoCovec' := fun _ _ _ ↦ by
        simp only [add_apply, T₁.map_J_holoCovec', T₂.map_J_holoCovec']; ring
      map_J_antiCovec' := fun _ _ _ ↦ by
        simp only [add_apply, T₁.map_J_antiCovec', T₂.map_J_antiCovec']; ring
      smooth' := fun x₀ ↦ ((T₁.smooth' x₀).add (T₂.smooth' x₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ext _; simp) }

instance instNeg : Neg (MixedTensorField E M m n p q) where
  neg T :=
    { toFun := fun x ↦ -T.toFun x
      map_J_holoVec' := fun _ _ _ ↦ by simp only [neg_apply, T.map_J_holoVec']; ring
      map_J_antiVec' := fun _ _ _ ↦ by simp only [neg_apply, T.map_J_antiVec']; ring
      map_J_holoCovec' := fun _ _ _ ↦ by simp only [neg_apply, T.map_J_holoCovec']; ring
      map_J_antiCovec' := fun _ _ _ ↦ by simp only [neg_apply, T.map_J_antiCovec']; ring
      smooth' := fun x₀ ↦ (T.smooth' x₀).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ext _; simp) }

instance instSub : Sub (MixedTensorField E M m n p q) where
  sub T₁ T₂ :=
    { toFun := fun x ↦ T₁.toFun x - T₂.toFun x
      map_J_holoVec' := fun _ _ _ ↦ by
        simp only [sub_apply, T₁.map_J_holoVec', T₂.map_J_holoVec']; ring
      map_J_antiVec' := fun _ _ _ ↦ by
        simp only [sub_apply, T₁.map_J_antiVec', T₂.map_J_antiVec']; ring
      map_J_holoCovec' := fun _ _ _ ↦ by
        simp only [sub_apply, T₁.map_J_holoCovec', T₂.map_J_holoCovec']; ring
      map_J_antiCovec' := fun _ _ _ ↦ by
        simp only [sub_apply, T₁.map_J_antiCovec', T₂.map_J_antiCovec']; ring
      smooth' := fun x₀ ↦ ((T₁.smooth' x₀).sub (T₂.smooth' x₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ext _; simp) }

instance instSMulComplex : SMul ℂ (MixedTensorField E M m n p q) where
  smul c T :=
    { toFun := fun x ↦ c • T.toFun x
      map_J_holoVec' := fun _ _ _ ↦ by
        simp only [smul_apply, smul_eq_mul, T.map_J_holoVec']; ring
      map_J_antiVec' := fun _ _ _ ↦ by
        simp only [smul_apply, smul_eq_mul, T.map_J_antiVec']; ring
      map_J_holoCovec' := fun _ _ _ ↦ by
        simp only [smul_apply, smul_eq_mul, T.map_J_holoCovec']; ring
      map_J_antiCovec' := fun _ _ _ ↦ by
        simp only [smul_apply, smul_eq_mul, T.map_J_antiCovec']; ring
      smooth' := fun x₀ ↦ ((contDiff_const_smul c).contDiffAt.comp_contMDiffAt
        (T.smooth' x₀)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by ext _; simp) }

instance instSMulReal : SMul ℝ (MixedTensorField E M m n p q) where smul r T := (r : ℂ) • T

instance instAddCommGroup : AddCommGroup (MixedTensorField E M m n p q) where
  add_assoc _ _ _ := by ext x arg; exact add_assoc _ _ _
  zero_add _ := by ext x arg; exact zero_add _
  add_zero _ := by ext x arg; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext x arg; exact neg_add_cancel _
  add_comm _ _ := by ext x arg; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext x arg; exact sub_eq_add_neg _ _

instance instModuleComplex : Module ℂ (MixedTensorField E M m n p q) where
  one_smul _ := by ext x arg; exact one_mul _
  mul_smul _ _ _ := by ext x arg; exact mul_assoc _ _ _
  smul_zero _ := by ext x arg; exact mul_zero _
  smul_add _ _ _ := by ext x arg; exact mul_add _ _ _
  add_smul _ _ _ := by ext x arg; exact add_mul _ _ _
  zero_smul _ := by ext x arg; exact zero_mul _

@[simp, grind =] theorem zero_eval (x : M) (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    (0 : MixedTensorField E M m n p q).eval x arg = 0 := by rfl

@[simp, grind =] theorem add_eval (T₁ T₂ : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    (T₁ + T₂).eval x arg = T₁.eval x arg + T₂.eval x arg := by rfl

@[simp, grind =] theorem neg_eval (T : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    (-T).eval x arg = -T.eval x arg := by rfl

@[simp, grind =] theorem sub_eval (T₁ T₂ : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    (T₁ - T₂).eval x arg = T₁.eval x arg - T₂.eval x arg := by rfl

@[simp, grind =] theorem smul_eval (c : ℂ) (T : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    (c • T).eval x arg = c * T.eval x arg := by rfl

@[simp, grind =] theorem real_smul_eval (r : ℝ) (T : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    (r • T).eval x arg = (r : ℂ) * T.eval x arg := by rfl

@[simp, grind =] theorem sum_eval {ι : Type*} (s : Finset ι)
    (f : ι → MixedTensorField E M m n p q) (x : M)
    (arg : ∀ t, TensorSlotSpace E M m p n q x t) :
    (∑ i ∈ s, f i).eval x arg = ∑ i ∈ s, (f i).eval x arg := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end MixedTensorField

/-- Pointwise multiplication of a `MixedTensorField E M m n p q` by a smooth complex scalar
function $\varphi \in C^\infty(M, \mathbb{C})$. -/
def smoothScalarSMul {m n p q : ℕ}
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (T : MixedTensorField E M m n p q) :
    MixedTensorField E M m n p q where
  toFun x := φ x • T.toFun x
  map_J_holoVec' _ _ _ := by simp only [smul_apply, smul_eq_mul, T.map_J_holoVec']; ring
  map_J_antiVec' _ _ _ := by simp only [smul_apply, smul_eq_mul, T.map_J_antiVec']; ring
  map_J_holoCovec' _ _ _ := by simp only [smul_apply, smul_eq_mul, T.map_J_holoCovec']; ring
  map_J_antiCovec' _ _ _ := by simp only [smul_apply, smul_eq_mul, T.map_J_antiCovec']; ring
  smooth' x₀ :=
    ((contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := ContinuousMultilinearMap ℝ
      (TensorModelSlotSpace E m p n q) ℂ)).comp_contMDiffAt
      ((φ.contMDiff x₀).prodMk_space (T.smooth' x₀))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ext _; simp)

@[simp, grind =] theorem smoothScalarSMul_eval {m n p q : ℕ}
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (T : MixedTensorField E M m n p q) (x : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q x s) :
    (smoothScalarSMul φ T).eval x arg = φ x * T.eval x arg := by rfl

/-! ### 2. Functorial pullback along local biholomorphisms and Lie group invariance -/

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {P : Type*} [TopologicalSpace P] [ChartedSpace E'' P] [IsManifold 𝓘(ℂ, E'') ∞ P]

private def pullSlot {m n p q : ℕ} {f : M → N}
    (hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (y : M) (s : TensorSlotIdx m p n q) :
    TensorSlotSpace E M m p n q y s →L[ℝ] TensorSlotSpace E' N m p n q (f y) s :=
  let df := hfR.mfderivToContinuousLinearEquiv (by simp) y
  s.casesOn
    (motive := fun s ↦ TensorSlotSpace E M m p n q y s →L[ℝ] TensorSlotSpace E' N m p n q (f y) s)
    (fun _ ↦ df.symm.toContinuousLinearMap.precomp ℝ)
    (fun s' ↦ s'.casesOn (fun _ ↦ df.symm.toContinuousLinearMap.precomp ℝ)
      (fun s'' ↦ s''.casesOn (fun _ ↦ df.toContinuousLinearMap) (fun _ ↦ df.toContinuousLinearMap)))

private theorem mfderiv_commute_ofComplexManifold {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (y : M) (v : TangentSpace 𝓘(ℝ, E) y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f y (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M y v) =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E' N (f y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f y v) :=
  (TauCeti.isPseudoholomorphic_iff.mp (TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hf.mdifferentiable (by simp))) y).mfderiv_apply_commute v

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E') ∞ N] in
private theorem mfderivEquiv_apply {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (y : M) (v : TangentSpace 𝓘(ℝ, E) y) :
    (hf.mfderivToContinuousLinearEquiv (by simp) y) v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f y v :=
  DFunLike.congr_fun (hf.mfderivToContinuousLinearEquiv_coe (by simp) y) v

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E') ∞ N] in
private theorem pullSlot_comp_update {m n p q : ℕ} {f : M → N}
    (hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (y : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q y s) (s₀ : TensorSlotIdx m p n q)
    {a : TensorSlotSpace E M m p n q y s₀} {b : TensorSlotSpace E' N m p n q (f y) s₀}
    (h : pullSlot (m := m) (n := n) (p := p) (q := q) hfR y s₀ a = b) :
    (fun s ↦ pullSlot (m := m) (n := n) (p := p) (q := q) hfR y s (Function.update arg s₀ a s)) =
      Function.update (fun s ↦ pullSlot (m := m) (n := n) (p := p) (q := q) hfR y s (arg s))
        s₀ b := by
  funext s; by_cases hs : s = s₀; · subst hs; simp [h]
  · simp [hs]

private theorem pullSlot_dualAlmostComplex {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (y : M)
    (α : TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) :
    (dualAlmostComplex y α).comp
        ((hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp)
          y).symm.toContinuousLinearMap =
      dualAlmostComplex (f y)
        (α.comp ((hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp)
          y).symm.toContinuousLinearMap) := by
  let hfR := hf.restrictScalars ℝ; let df := hfR.mfderivToContinuousLinearEquiv (by simp) y
  ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    dualAlmostComplex_apply]
  congr 1; apply df.injective
  rw [df.apply_symm_apply, mfderivEquiv_apply hfR y, mfderiv_commute_ofComplexManifold hf y,
    ← mfderivEquiv_apply hfR y, df.apply_symm_apply]

private theorem pullSlot_ofComplexManifold {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (y : M) (v : TangentSpace 𝓘(ℝ, E) y) :
    ((hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp) y)
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M y v) =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E' N (f y)
        (((hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp) y) v) := by
  rw [mfderivEquiv_apply (hf.restrictScalars ℝ) y, mfderivEquiv_apply (hf.restrictScalars ℝ) y]
  exact mfderiv_commute_ofComplexManifold hf y v

/-- Pullback of a `MixedTensorField E' N m n p q` along a local biholomorphism
`f : M → N` (`hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f`). -/
def MixedTensorField.mpullback {m n p q : ℕ} (T : MixedTensorField E' N m n p q)
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    MixedTensorField E M m n p q :=
  let hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  { toFun := fun y ↦ (T.toFun (f y)).compContinuousLinearMap (pullSlot hfR y)
    map_J_holoVec' := fun y i arg ↦ by
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rw [pullSlot_comp_update hfR y arg (Sum.inl i) (pullSlot_dualAlmostComplex hf y _)]
      exact T.map_J_holoVec' (f y) i _
    map_J_antiVec' := fun y k arg ↦ by
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rw [pullSlot_comp_update hfR y arg (Sum.inr (Sum.inl k)) (pullSlot_dualAlmostComplex hf y _)]
      exact T.map_J_antiVec' (f y) k _
    map_J_holoCovec' := fun y j arg ↦ by
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rw [pullSlot_comp_update hfR y arg (Sum.inr (Sum.inr (Sum.inl j)))
        (pullSlot_ofComplexManifold hf y _)]
      exact T.map_J_holoCovec' (f y) j _
    map_J_antiCovec' := fun y ℓ arg ↦ by
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rw [pullSlot_comp_update hfR y arg (Sum.inr (Sum.inr (Sum.inr ℓ)))
        (pullSlot_ofComplexManifold hf y _)]
      exact T.map_J_antiCovec' (f y) ℓ _
    smooth' := fun x₀ ↦ by
      let eM := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
      let eN := trivializationAt E' (TangentSpace 𝓘(ℝ, E')) (f x₀)
      let Φ := (hfR x₀).localInverse
      have hΦ_x₀ : Φ (f x₀) = x₀ := (hfR x₀).localInverse_left_inv (hfR x₀).localInverse_mem_target
      have hf_cont : ContinuousAt f x₀ := (hfR.contMDiff x₀).continuousAt
      let L_fwd : M → E →L[ℝ] E' :=
        inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E') id f (fun z ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z) x₀
      let L_bwd : M → E' →L[ℝ] E := fun y ↦ inTangentCoordinates 𝓘(ℝ, E') 𝓘(ℝ, E) id Φ
        (fun z ↦ mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ z) (f x₀) (f y)
      have hLfwd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E') ∞ L_fwd x₀ :=
        (hfR.contMDiff x₀).mfderiv_const (by simp)
      have hLbwd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E' →L[ℝ] E) ∞ L_bwd x₀ :=
        ((hfR x₀).contMDiffAt_localInverse.mfderiv_const (by simp)).comp x₀ (hfR.contMDiff x₀)
      let g : ∀ s : TensorSlotIdx m p n q,
          M → TensorModelSlotSpace E m p n q s →L[ℝ] TensorModelSlotSpace E' m p n q s :=
        fun s y ↦ s.casesOn
          (motive := fun s ↦
            TensorModelSlotSpace E m p n q s →L[ℝ] TensorModelSlotSpace E' m p n q s)
          (fun _ ↦ (L_bwd y).precomp ℝ)
          (fun s' ↦ s'.casesOn (fun _ ↦ (L_bwd y).precomp ℝ)
            (fun s'' ↦ s''.casesOn (fun _ ↦ L_fwd y) (fun _ ↦ L_fwd y)))
      have hg : ∀ s, ContMDiffAt 𝓘(ℝ, E)
          𝓘(ℝ, TensorModelSlotSpace E m p n q s →L[ℝ] TensorModelSlotSpace E' m p n q s) ∞
          (g s) x₀ := by
        rintro (i | k | j | ℓ)
        exacts [hLbwd.clm_precomp, hLbwd.clm_precomp, hLfwd, hLfwd]
      refine (contMDiffAt_compContinuousLinearMap ((T.smooth' (f x₀)).comp x₀ (hfR.contMDiff x₀))
        hg).congr_of_eventuallyEq ?_
      filter_upwards [eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
        hf_cont.preimage_mem_nhds (eN.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ (f x₀))),
        Φ.open_target.mem_nhds (hfR x₀).localInverse_mem_target,
        hf_cont.preimage_mem_nhds (Φ.open_source.mem_nhds (hfR x₀).localInverse_mem_source)] with
        y hyM hfyN hytgt hfysrc
      have hΦ_inv : Φ (f y) = y := (hfR x₀).localInverse_left_inv hytgt
      have h_mfderiv_Φ (w : TangentSpace 𝓘(ℝ, E') (f y)) :
          (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (f y) w : E) =
            ((hfR.mfderivToContinuousLinearEquiv (by simp) y).symm w : E) := by
        let df := hfR.mfderivToContinuousLinearEquiv (by simp) y
        have h1 := DFunLike.congr_fun (hasMFDerivAt_unique
          (((hfR x₀).contMDiffOn_localInverse.contMDiffAt
            (Φ.open_source.mem_nhds hfysrc)).mdifferentiableAt (by simp)
            |>.hasMFDerivAt.comp y (hfR.mdifferentiable (by simp) y).hasMFDerivAt)
          ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) (x := y)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hytgt)
              fun z hz ↦ (hfR x₀).localInverse_left_inv hz))) (df.symm w)
        have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f y (df.symm w) = w := by
          rw [← mfderivEquiv_apply hfR y (df.symm w)]; exact df.apply_symm_apply w
        have ht : ∀ {a b : M} (hab : a = b) (z : TangentSpace 𝓘(ℝ, E) a),
            (tangentSpaceCast 𝓘(ℝ, E) a b z : E) = (z : E) := by rintro a _ rfl z; rfl
        have h1' : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (f y) w =
            tangentSpaceCast 𝓘(ℝ, E) y (Φ (f y)) (df.symm w) := by
          simpa [ContinuousLinearMap.coe_comp, h3] using h1
        exact (congrArg (fun z : TangentSpace 𝓘(ℝ, E) (Φ (f y)) ↦ (z : E)) h1').trans
          (ht hΦ_inv.symm (df.symm w))
      have hL_bwd (w : E') : L_bwd y w = eM.continuousLinearMapAt ℝ y
          ((hfR.mfderivToContinuousLinearEquiv (by simp) y).symm (eN.symmL ℝ (f y) w)) := by
        dsimp only [L_bwd, inTangentCoordinates, ContinuousLinearMap.inCoordinates]
        simp only [ContinuousLinearMap.comp_apply, id_eq]
        have hc : ∀ {x₁ p₁ x₂ p₂ : M} {v₁ : TangentSpace 𝓘(ℝ, E) p₁}
            {v₂ : TangentSpace 𝓘(ℝ, E) p₂}, x₁ = x₂ → p₁ = p₂ → (v₁ : E) = (v₂ : E) →
            (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁).continuousLinearMapAt ℝ p₁ v₁ =
              (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₂).continuousLinearMapAt ℝ p₂ v₂ := by
          rintro _ _ _ _ _ _ rfl rfl hvv; exact congrArg _ hvv
        exact hc hΦ_x₀ hΦ_inv (h_mfderiv_Φ (eN.symmL ℝ (f y) w))
      have heN_symmL_clm (w : TangentSpace 𝓘(ℝ, E') (f y)) :
          eN.symmL ℝ (f y) (eN.continuousLinearMapAt ℝ (f y) w) = w :=
        eN.symmL_continuousLinearMapAt (R := ℝ) hfyN w
      dsimp only [eM, eN] at hL_bwd heN_symmL_clm
      ext v
      simp only [Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine congrArg (T.toFun (f y)) (funext fun s ↦ ?_)
      rcases s with i | k | j | ℓ
      · ext w; simp only [g, slotTrivMap, pullSlot, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe, hL_bwd, heN_symmL_clm]
      · ext w; simp only [g, slotTrivMap, pullSlot, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe, hL_bwd, heN_symmL_clm]
      · dsimp only [g, slotTrivMap, pullSlot, L_fwd, inTangentCoordinates,
          ContinuousLinearMap.inCoordinates]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, id_eq,
          heN_symmL_clm]; exact mfderivEquiv_apply hfR y _
      · dsimp only [g, slotTrivMap, pullSlot, L_fwd, inTangentCoordinates,
          ContinuousLinearMap.inCoordinates]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, id_eq,
          heN_symmL_clm]; exact mfderivEquiv_apply hfR y _ }

namespace MixedTensorField

variable {m n p q : ℕ}

@[simp, grind =] theorem mpullback_eval (T : MixedTensorField E' N m n p q) (f : M → N)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (y : M)
    (arg : ∀ s, TensorSlotSpace E M m p n q y s) :
    (T.mpullback f hf).eval y arg =
      T.eval (f y) (fun s ↦
        let df := (hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp) y
        s.casesOn
          (motive := fun s ↦
            TensorSlotSpace E M m p n q y s → TensorSlotSpace E' N m p n q (f y) s)
          (fun _ α ↦ α.comp df.symm.toContinuousLinearMap)
          (fun s' ↦ s'.casesOn (fun _ α ↦ α.comp df.symm.toContinuousLinearMap)
            (fun s'' ↦ s''.casesOn (fun _ v ↦ df v) (fun _ v ↦ df v))) (arg s)) := by
  change (T.toFun (f y)) (fun s ↦ pullSlot (hf.restrictScalars ℝ) y s (arg s)) = _
  congr 1; funext s; rcases s with i | k | j | ℓ <;> rfl

theorem mpullback_add (T₁ T₂ : MixedTensorField E' N m n p q) (f : M → N)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    (T₁ + T₂).mpullback f hf = T₁.mpullback f hf + T₂.mpullback f hf := by
  ext y arg; simp only [toFun_apply, mpullback_eval, add_eval]

theorem mpullback_smul (c : ℂ) (T : MixedTensorField E' N m n p q) (f : M → N)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    (c • T).mpullback f hf = c • T.mpullback f hf := by
  ext y arg; simp only [toFun_apply, mpullback_eval, smul_eval]

theorem mpullback_sum {ι : Type*} (s : Finset ι) (T : ι → MixedTensorField E' N m n p q)
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    (∑ i ∈ s, T i).mpullback f hf = ∑ i ∈ s, (T i).mpullback f hf := by
  classical
  induction s using Finset.induction_on with
  | empty => ext y arg; simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mpullback_add, ih]

theorem mpullback_smoothScalarSMul (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℂ), ℂ⟯)
    (T : MixedTensorField E' N m n p q) (f : M → N)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    (smoothScalarSMul φ T).mpullback f hf =
      smoothScalarSMul (φ.comp ⟨f, (hf.restrictScalars ℝ).contMDiff⟩) (T.mpullback f hf) := by
  ext y arg; simp only [toFun_apply, mpullback_eval, smoothScalarSMul_eval]; rfl

theorem mpullback_id (T : MixedTensorField E M m n p q)
    (hid : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (id : M → M)) :
    T.mpullback id hid = T := by
  ext y arg; simp only [toFun_apply, mpullback_eval]
  have hdf : ∀ v, (hid.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp) y v = v :=
    fun v ↦ by rw [mfderivEquiv_apply (hid.restrictScalars ℝ) y v, mfderiv_id]; rfl
  have hsymm : ∀ v,
      ((hid.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp) y).symm v = v := fun v ↦
    ((hid.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp) y).injective
      (by rw [ContinuousLinearEquiv.apply_symm_apply, hdf])
  refine congrArg (T.eval y) (funext fun s ↦ ?_)
  rcases s with i | k | j | ℓ; exacts [by ext w; simp [hsymm w], by ext w; simp [hsymm w],
    hdf _, hdf _]

theorem mpullback_comp (T : MixedTensorField E'' P m n p q)
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (g : N → P) (hg : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E'') ∞ g)
    (hgf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E'') ∞ (g ∘ f)) :
    (T.mpullback g hg).mpullback f hf = T.mpullback (g ∘ f) hgf := by
  ext y arg; simp only [toFun_apply, mpullback_eval]
  have hfR := hf.restrictScalars ℝ; have hgR := hg.restrictScalars ℝ
  have hgfR := hgf.restrictScalars ℝ
  have hfwd : ∀ v : TangentSpace 𝓘(ℝ, E) y,
      hgfR.mfderivToContinuousLinearEquiv (by simp) y v =
        hgR.mfderivToContinuousLinearEquiv (by simp) (f y)
          (hfR.mfderivToContinuousLinearEquiv (by simp) y v) := fun v ↦ by
    rw [mfderivEquiv_apply hgfR y v, mfderivEquiv_apply hgR (f y), mfderivEquiv_apply hfR y v,
      mfderiv_comp y (hgR.mdifferentiable (by simp) (f y)) (hfR.mdifferentiable (by simp) y)]; rfl
  have hsymm : ∀ w : TangentSpace 𝓘(ℝ, E'') (g (f y)),
      (hgfR.mfderivToContinuousLinearEquiv (by simp) y).symm w =
        (hfR.mfderivToContinuousLinearEquiv (by simp) y).symm
          ((hgR.mfderivToContinuousLinearEquiv (by simp) (f y)).symm w) := fun w ↦
    (hgfR.mfderivToContinuousLinearEquiv (by simp) y).injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply, hfwd,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply])
  refine congrArg (T.eval (g (f y))) (funext fun s ↦ ?_)
  rcases s with i | k | j | ℓ; exacts [by ext w; simp [hsymm w], by ext w; simp [hsymm w],
    (hfwd _).symm, (hfwd _).symm]

theorem mpullback_congr (T : MixedTensorField E' N m n p q) {f f' : M → N} (heq : f = f')
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (hf' : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f') :
    T.mpullback f hf = T.mpullback f' hf' := by subst heq; rfl

/-- Left-invariance of a `MixedTensorField E G m n p q` on a complex Lie group `G`: pullback
along every left translation `(g * ·)` fixes `T`. -/
def IsLeftInvariant {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] (T : MixedTensorField E G m n p q) : Prop :=
  ∀ g : G, T.mpullback (g * ·) (isLocalDiffeomorph_mulLeft g) = T

@[simp, grind =] theorem isLeftInvariant_iff {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] {T : MixedTensorField E G m n p q} :
    T.IsLeftInvariant ↔
      ∀ g : G, T.mpullback (g * ·) (isLocalDiffeomorph_mulLeft g) = T := Iff.rfl

/-- Right-invariance of a `MixedTensorField E G m n p q` on a complex Lie group `G`: pullback
along every right translation `(· * g)` fixes `T`. -/
def IsRightInvariant {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] (T : MixedTensorField E G m n p q) : Prop :=
  ∀ g : G, T.mpullback (· * g) (isLocalDiffeomorph_mulRight g) = T

@[simp, grind =] theorem isRightInvariant_iff {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] {T : MixedTensorField E G m n p q} :
    T.IsRightInvariant ↔
      ∀ g : G, T.mpullback (· * g) (isLocalDiffeomorph_mulRight g) = T := Iff.rfl

end MixedTensorField

end Pullback

end GeneralTensor

/-! ### 3. Invariant frame tensor basis on `SimpConnAlmostAbelian ℵ` -/

section AlmostAbelianTensors

private abbrev AAE (ℵ : MultFunc) := (Fin (multDim ℵ) → ℂ) × ℂ
private abbrev AATS (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :=
  TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p

private theorem ofComplexManifold_aa (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : AATS ℵ p) :
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (AAE ℵ)
      (SimpConnAlmostAbelian ℵ) p v = almostComplexStruct ℵ p v :=
  (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply p (tangentToModel v)).trans
    (almostComplexStruct_apply ℵ p (tangentToModel v)).symm

private theorem aa_symmL_eq_id (ℵ : MultFunc) (x₀ y : SimpConnAlmostAbelian ℵ) (v : AAE ℵ) :
    (trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀).symmL ℝ y v =
      modelToTangent y v :=
  DFunLike.congr_fun (TangentBundle.symmL_model_space (𝕜 := ℝ) (F := AAE ℵ)
    (SimpConnAlmostAbelian.toProd ℵ x₀) (SimpConnAlmostAbelian.toProd ℵ y)) v

private theorem aa_clmAt_eq_id (ℵ : MultFunc) (x₀ y : SimpConnAlmostAbelian ℵ)
    (v : AATS ℵ y) :
    (trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀).continuousLinearMapAt ℝ y v =
      tangentToModel v :=
  DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (F := AAE ℵ)
    (SimpConnAlmostAbelian.toProd ℵ x₀) (SimpConnAlmostAbelian.toProd ℵ y)) v

/-- Complex `(1, 0)` pairing of a tangent vector `X` with a real covector `α`:
$\langle X^{(1,0)}, \alpha \rangle = \alpha(X) - i\,\alpha(J X)$. -/
def holoVecPair {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (X : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p)
    (α : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ) : ℂ :=
  (α X : ℂ) - Complex.I * (α (almostComplexStruct ℵ p X) : ℂ)

/-- Complex `(0, 1)` pairing of a tangent vector `X` with a real covector `α`:
$\langle X^{(0,1)}, \alpha \rangle = \alpha(X) + i\,\alpha(J X)$. -/
def antiHoloVecPair {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (X : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p)
    (α : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ) : ℂ :=
  (α X : ℂ) + Complex.I * (α (almostComplexStruct ℵ p X) : ℂ)

@[simp]
theorem conj_holoVecPair {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (X : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p)
    (α : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ) :
    conj (holoVecPair p X α) = antiHoloVecPair p X α := by
  simp only [holoVecPair, antiHoloVecPair, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

@[simp]
theorem holoVecPair_dualAlmostComplex {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (X : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p)
    (α : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ) :
    holoVecPair p X (dualAlmostComplex p α) = Complex.I * holoVecPair p X α := by
  have hJJ := (almostComplexStruct ℵ).apply_apply p X
  simp only [holoVecPair, dualAlmostComplex_apply, ofComplexManifold_aa, hJJ, map_neg,
    Complex.ofReal_neg]
  apply Complex.ext <;> simp

@[simp]
theorem antiHoloVecPair_dualAlmostComplex {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (X : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p)
    (α : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ) :
    antiHoloVecPair p X (dualAlmostComplex p α) = -Complex.I * antiHoloVecPair p X α := by
  have hJJ := (almostComplexStruct ℵ).apply_apply p X
  simp only [antiHoloVecPair, dualAlmostComplex_apply, ofComplexManifold_aa, hJJ, map_neg,
    Complex.ofReal_neg]
  apply Complex.ext <;> simp

private theorem vecPair_pullback {ℵ : MultFunc} (c : ℂ)
    (f : SimpConnAlmostAbelian ℵ → SimpConnAlmostAbelian ℵ)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, AAE ℵ) 𝓘(ℂ, AAE ℵ) ∞ f)
    {hle} (p : SimpConnAlmostAbelian ℵ) (X : AATS ℵ p) (Y : AATS ℵ (f p))
    (hY : Y = mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) f p X) (α : AATS ℵ p →L[ℝ] ℝ) :
    let df := (hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv hle p
    ((α.comp df.symm.toContinuousLinearMap) Y : ℂ) +
        c * ((α.comp df.symm.toContinuousLinearMap) (almostComplexStruct ℵ (f p) Y) : ℂ) =
      (α X : ℂ) + c * (α (almostComplexStruct ℵ p X) : ℂ) := by
  intro df
  have hY' : Y = df X := hY.trans (mfderivEquiv_apply (hf.restrictScalars ℝ) p X).symm
  have hJ : almostComplexStruct ℵ (f p) (df X) = df (almostComplexStruct ℵ p X) := by
    rw [← ofComplexManifold_aa, ← ofComplexManifold_aa]
    exact (pullSlot_ofComplexManifold hf p X).symm
  rw [hY', hJ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private def vecPairCLM {ℵ : MultFunc} (c : ℂ) (p : SimpConnAlmostAbelian ℵ) (X : AATS ℵ p) :
    (AATS ℵ p →L[ℝ] ℝ) →L[ℝ] ℂ where
  toFun α := (α X : ℂ) + c * (α (almostComplexStruct ℵ p X) : ℂ)
  map_add' α β := by simp; ring
  map_smul' r α := by simp [Complex.real_smul]; ring
  cont := (Complex.continuous_ofReal.comp (continuous_eval_const X)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_eval_const (almostComplexStruct ℵ p X))))

@[simp] private theorem vecPairCLM_apply {ℵ : MultFunc} (c : ℂ) (p : SimpConnAlmostAbelian ℵ)
    (X : AATS ℵ p) (α : AATS ℵ p →L[ℝ] ℝ) :
    vecPairCLM c p X α = (α X : ℂ) + c * (α (almostComplexStruct ℵ p X) : ℂ) := rfl

private theorem norm_modelVecPair_apply_le {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℂ E₀] (c : ℂ) (w : E₀) (α : E₀ →L[ℝ] ℝ) :
    ‖(α w : ℂ) + c * (α (Complex.I • w) : ℂ)‖ ≤ (1 + ‖c‖) * ‖w‖ * ‖α‖ := by
  have hIw : ‖Complex.I • w‖ = ‖w‖ := by simp [norm_smul]
  calc ‖(α w : ℂ) + c * (α (Complex.I • w) : ℂ)‖
      ≤ ‖(α w : ℂ)‖ + ‖c * (α (Complex.I • w) : ℂ)‖ := norm_add_le _ _
    _ = ‖α w‖ + ‖c‖ * ‖α (Complex.I • w)‖ := by simp
    _ ≤ ‖α‖ * ‖w‖ + ‖c‖ * (‖α‖ * ‖Complex.I • w‖) :=
      add_le_add (α.le_opNorm w) (mul_le_mul_of_nonneg_left (α.le_opNorm _) (norm_nonneg c))
    _ = (1 + ‖c‖) * ‖w‖ * ‖α‖ := by rw [hIw]; ring

private def modelVecPairFun (E₀ : Type*) [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
    (c : ℂ) (w : E₀) : (E₀ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ (α w : ℂ) + c * (α (Complex.I • w) : ℂ)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }
    ((1 + ‖c‖) * ‖w‖) (norm_modelVecPair_apply_le c w)

@[simp]
private theorem modelVecPairFun_apply (E₀ : Type*) [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
    (c : ℂ) (w : E₀) (α : E₀ →L[ℝ] ℝ) :
    modelVecPairFun E₀ c w α = (α w : ℂ) + c * (α (Complex.I • w) : ℂ) := rfl

private theorem contDiff_modelVecPairFun (E₀ : Type*) [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
    (c : ℂ) : ContDiff ℝ ∞ (fun w : E₀ ↦ modelVecPairFun E₀ c w) :=
  IsBoundedLinearMap.contDiff
    { map_add := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun α ↦ by
        change modelVecPairFun E₀ c (w₁ + w₂) α =
          modelVecPairFun E₀ c w₁ α + modelVecPairFun E₀ c w₂ α
        simp only [modelVecPairFun_apply, smul_add, map_add, Complex.ofReal_add]; ring
      map_smul := fun r w ↦ ContinuousLinearMap.ext fun α ↦ by
        have hI : Complex.I • ((r : ℝ) • w) = (r : ℝ) • (Complex.I • w) := smul_comm _ _ _
        change modelVecPairFun E₀ c (r • w) α = r • (modelVecPairFun E₀ c w α)
        rw [modelVecPairFun_apply, modelVecPairFun_apply, hI]
        simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]; ring
      bound := ⟨1 + ‖c‖, by positivity, fun w ↦ ContinuousLinearMap.opNorm_le_bound _
        (by positivity) fun α ↦ (norm_modelVecPair_apply_le c w α).trans_eq (by ring)⟩ }

private theorem contMDiffAt_modelVecPair {ℵ : MultFunc} (c : ℂ)
    (V : ∀ x : SimpConnAlmostAbelian ℵ, AATS ℵ x)
    (hV : ContMDiff 𝓘(ℂ, AAE ℵ) 𝓘(ℂ, AAE ℵ) ω (fun x ↦ tangentToModel (V x)))
    (x₀ : SimpConnAlmostAbelian ℵ) :
    ContMDiffAt 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, (AAE ℵ →L[ℝ] ℝ) →L[ℝ] ℂ) ∞
      (fun y ↦ (vecPairCLM c y (V y)).comp (((trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ))
        x₀).continuousLinearMapAt ℝ y).precomp ℝ)) x₀ := by
  have hVr : ContMDiff 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) ∞ (fun x ↦ tangentToModel (V x)) :=
    ((contMDiff_iff_contDiff.mp hV).restrict_scalars ℝ).of_le le_top |>.contMDiff
  refine ((contDiff_modelVecPairFun (AAE ℵ) c).comp_contMDiffAt
    (hVr x₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      ContinuousLinearMap.ext fun α₀ ↦ ?_)
  dsimp only [Function.comp_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    vecPairCLM_apply, aa_clmAt_eq_id, modelVecPairFun_apply, tangentToModel_almostComplexStruct]

private theorem contMDiffAt_inCoord_degreeOne {ℵ : MultFunc}
    (φ : SmoothComplexOneForm ℵ) (x₀ : SimpConnAlmostAbelian ℵ) :
    ContMDiffAt 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ →L[ℝ] ℂ) ∞
      (fun y ↦ (TauCeti.SmoothForm.degreeOneEquiv φ y).comp
        ((trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀).symmL ℝ y)) x₀ := by
  refine ((contMDiffAt_hom_bundle _).mp
    ((TauCeti.SmoothForm.degreeOneEquiv φ).contMDiff x₀)).2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.ext fun v₀ ↦ ?_)
  simp [inCoordinates, ContinuousLinearMap.inCoordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization]

/-- Real part $\mathrm{Re}(X^j)$ of the left-invariant holomorphic coframe `1`-form `X^j`. -/
def realPartLeftHoloCoframe (ℵ : MultFunc) (j : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ :=
  Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (leftHoloCoframe ℵ j) p)

/-- Definitional unfolding of `realPartLeftHoloCoframe`. -/
theorem realPartLeftHoloCoframe_def (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    realPartLeftHoloCoframe ℵ j p =
      Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (leftHoloCoframe ℵ j) p) := by rfl

/-- Real part $\mathrm{Re}(X_R^j)$ of the right-invariant holomorphic coframe `1`-form `X_R^j`.
-/
def realPartRightHoloCoframe (ℵ : MultFunc) (j : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ :=
  Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (rightHoloCoframe ℵ j) p)

/-- Definitional unfolding of `realPartRightHoloCoframe`. -/
theorem realPartRightHoloCoframe_def (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    realPartRightHoloCoframe ℵ j p =
      Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (rightHoloCoframe ℵ j) p) := by rfl

@[simp]
theorem realPartLeftHoloCoframe_apply (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    realPartLeftHoloCoframe ℵ j p v = ((leftHoloCoframe ℵ j).1 p ![v]).re := by
  simp [realPartLeftHoloCoframe, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

@[simp]
theorem realPartRightHoloCoframe_apply (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    realPartRightHoloCoframe ℵ j p v = ((rightHoloCoframe ℵ j).1 p ![v]).re := by
  simp [realPartRightHoloCoframe, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

private theorem realPartCoframe_almostComplexStruct {ℵ : MultFunc} (φ : SmoothComplexOneForm ℵ)
    (hφ : φ.IsOfType (almostComplexStruct ℵ) 1 0) (p : SimpConnAlmostAbelian ℵ) (v : AATS ℵ p) :
    (Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv φ p)) (almostComplexStruct ℵ p v) =
      -(φ.1 p ![v]).im := by
  have h := (TauCeti.SmoothForm.isOfType_one_zero_iff.mp hφ) p v
  simp [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, h]

theorem realPartLeftHoloCoframe_almostComplexStruct (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    realPartLeftHoloCoframe ℵ j p (almostComplexStruct ℵ p v) =
      -((leftHoloCoframe ℵ j).1 p ![v]).im :=
  realPartCoframe_almostComplexStruct (leftHoloCoframe ℵ j) (isOfType_leftHoloCoframe ℵ j) p v

theorem realPartRightHoloCoframe_almostComplexStruct (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    realPartRightHoloCoframe ℵ j p (almostComplexStruct ℵ p v) =
      -((rightHoloCoframe ℵ j).1 p ![v]).im :=
  realPartCoframe_almostComplexStruct (rightHoloCoframe ℵ j) (isOfType_rightHoloCoframe ℵ j) p v

@[simp, grind =]
theorem holoVecPair_leftHoloFrame_realPartLeftHoloCoframe (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    holoVecPair p (leftHoloFrame ℵ i p) (realPartLeftHoloCoframe ℵ j p) =
      if i = j then 1 else 0 := by
  rw [holoVecPair, realPartLeftHoloCoframe_almostComplexStruct, realPartLeftHoloCoframe_apply,
    leftHoloCoframe_apply_leftHoloFrame]
  by_cases h : i = j <;> simp [h, Ne.symm]

@[simp, grind =]
theorem antiHoloVecPair_leftHoloFrame_realPartLeftHoloCoframe (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    antiHoloVecPair p (leftHoloFrame ℵ i p) (realPartLeftHoloCoframe ℵ j p) =
      if i = j then 1 else 0 := by
  rw [antiHoloVecPair, realPartLeftHoloCoframe_almostComplexStruct, realPartLeftHoloCoframe_apply,
    leftHoloCoframe_apply_leftHoloFrame]
  by_cases h : i = j <;> simp [h, Ne.symm]

@[simp, grind =]
theorem holoVecPair_rightHoloFrame_realPartRightHoloCoframe (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    holoVecPair p (rightHoloFrame ℵ i p) (realPartRightHoloCoframe ℵ j p) =
      if i = j then 1 else 0 := by
  rw [holoVecPair, realPartRightHoloCoframe_almostComplexStruct, realPartRightHoloCoframe_apply,
    rightHoloCoframe_apply_rightHoloFrame]
  by_cases h : i = j <;> simp [h, Ne.symm]

@[simp, grind =]
theorem antiHoloVecPair_rightHoloFrame_realPartRightHoloCoframe (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    antiHoloVecPair p (rightHoloFrame ℵ i p) (realPartRightHoloCoframe ℵ j p) =
      if i = j then 1 else 0 := by
  rw [antiHoloVecPair, realPartRightHoloCoframe_almostComplexStruct,
    realPartRightHoloCoframe_apply, rightHoloCoframe_apply_rightHoloFrame]
  by_cases h : i = j <;> simp [h, Ne.symm]

/-- Every tangent vector `v` at `p` expands in `rightHoloFrame` via `rightHoloCoframe`. -/
theorem sum_rightHoloCoframe_smul_rightHoloFrame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    ∑ k : FrameIdx ℵ, ((rightHoloCoframe ℵ k).1 p ![v] : ℂ) •
      tangentToModel (rightHoloFrame ℵ k p) = tangentToModel v := by
  apply (modelToFrameVec ℵ).injective; ext i
  simp only [map_sum, Finset.sum_apply, map_smul, modelToFrameVec_rightHoloFrame, Pi.smul_apply,
    smul_eq_mul, rightHoloCoframe_apply, Matrix.cons_val_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ b, ∑ k, rightInvFormMatrix ℵ p.horiz k b * modelToFrameVec ℵ (tangentToModel v) b *
        rightInvVFMatrix ℵ p.horiz i k
      = ∑ b, (∑ k, rightInvVFMatrix ℵ p.horiz i k * rightInvFormMatrix ℵ p.horiz k b) *
          modelToFrameVec ℵ (tangentToModel v) b :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = modelToFrameVec ℵ (tangentToModel v) i := by
        simp_rw [← Matrix.mul_apply, rightInvVFMatrix_mul_rightInvFormMatrix, Matrix.one_apply]
        simp

private theorem vec_eq_sum_of_frame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (frame : FrameIdx ℵ → AATS ℵ p) (coframe : FrameIdx ℵ → SmoothComplexOneForm ℵ)
    (hsum : ∀ v, ∑ j : FrameIdx ℵ, ((coframe j).1 p ![v] : ℂ) •
      tangentToModel (frame j) = tangentToModel v)
    (v : AATS ℵ p) :
    v = ∑ j : FrameIdx ℵ,
      (((coframe j).1 p ![v]).re • frame j +
       ((coframe j).1 p ![v]).im • almostComplexStruct ℵ p (frame j)) := by
  refine (modelToTangent_tangentToModel v).symm.trans ?_
  rw [← hsum v]; change modelToTangent p (∑ j, _) = modelToTangent p (∑ j, tangentToModel _)
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((coframe j).1 p ![v] : ℂ) • tangentToModel (frame j) =
    ((coframe j).1 p ![v]).re • tangentToModel (frame j) +
      ((coframe j).1 p ![v]).im • tangentToModel (almostComplexStruct ℵ p (frame j))
  rw [tangentToModel_almostComplexStruct]
  conv_lhs => rw [← Complex.re_add_im ((coframe j).1 p ![v])]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- Exact real tangent-vector expansion in the left-invariant frame `{X_j, J X_j}`. -/
theorem vec_eq_sum_leftHoloFrame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    v = ∑ j : FrameIdx ℵ,
      (((leftHoloCoframe ℵ j).1 p ![v]).re • leftHoloFrame ℵ j p +
       ((leftHoloCoframe ℵ j).1 p ![v]).im • almostComplexStruct ℵ p (leftHoloFrame ℵ j p)) :=
  vec_eq_sum_of_frame ℵ p (fun j ↦ leftHoloFrame ℵ j p) (leftHoloCoframe ℵ)
    (sum_leftHoloCoframe_smul_leftHoloFrame ℵ p) v

/-- Exact real tangent-vector expansion in the right-invariant frame `{X^R_j, J X^R_j}`. -/
theorem vec_eq_sum_rightHoloFrame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    v = ∑ j : FrameIdx ℵ,
      (((rightHoloCoframe ℵ j).1 p ![v]).re • rightHoloFrame ℵ j p +
       ((rightHoloCoframe ℵ j).1 p ![v]).im • almostComplexStruct ℵ p (rightHoloFrame ℵ j p)) :=
  vec_eq_sum_of_frame ℵ p (fun j ↦ rightHoloFrame ℵ j p) (rightHoloCoframe ℵ)
    (sum_rightHoloCoframe_smul_rightHoloFrame ℵ p) v

private theorem covec_eq_sum_of_frame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (frame : FrameIdx ℵ → AATS ℵ p) (coframe : FrameIdx ℵ → SmoothComplexOneForm ℵ)
    (hco : ∀ j, (coframe j).IsOfType (almostComplexStruct ℵ) 1 0)
    (hsum : ∀ v, ∑ j : FrameIdx ℵ, ((coframe j).1 p ![v] : ℂ) •
      tangentToModel (frame j) = tangentToModel v)
    (α : AATS ℵ p →L[ℝ] ℝ) :
    α = ∑ j : FrameIdx ℵ,
      ((holoVecPair p (frame j) α).re •
          Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (coframe j) p) +
       (holoVecPair p (frame j) α).im •
          dualAlmostComplex p
            (Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (coframe j) p))) := by
  ext v; conv_lhs => rw [vec_eq_sum_of_frame ℵ p frame coframe hsum v]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, dualAlmostComplex_apply,
    ofComplexManifold_aa]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(TauCeti.SmoothForm.isOfType_one_zero_iff.mp (hco j)) p v, smul_eq_mul]
  simp [holoVecPair]; ring

/-- Exact real covector expansion in `{Re(X^j), J^* Re(X^j)}`. -/
theorem covec_eq_sum_realPartLeftHoloCoframe (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (α : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ) :
    α = ∑ j : FrameIdx ℵ,
      ((holoVecPair p (leftHoloFrame ℵ j p) α).re • realPartLeftHoloCoframe ℵ j p +
       (holoVecPair p (leftHoloFrame ℵ j p) α).im •
         dualAlmostComplex p (realPartLeftHoloCoframe ℵ j p)) :=
  covec_eq_sum_of_frame ℵ p (fun j ↦ leftHoloFrame ℵ j p) (leftHoloCoframe ℵ)
    (isOfType_leftHoloCoframe ℵ) (sum_leftHoloCoframe_smul_leftHoloFrame ℵ p) α

/-- Exact real covector expansion in `{Re(X_R^j), J^* Re(X_R^j)}`. -/
theorem covec_eq_sum_realPartRightHoloCoframe (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (α : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p →L[ℝ] ℝ) :
    α = ∑ j : FrameIdx ℵ,
      ((holoVecPair p (rightHoloFrame ℵ j p) α).re • realPartRightHoloCoframe ℵ j p +
       (holoVecPair p (rightHoloFrame ℵ j p) α).im •
         dualAlmostComplex p (realPartRightHoloCoframe ℵ j p)) :=
  covec_eq_sum_of_frame ℵ p (fun j ↦ rightHoloFrame ℵ j p) (rightHoloCoframe ℵ)
    (isOfType_rightHoloCoframe ℵ) (sum_rightHoloCoframe_smul_rightHoloFrame ℵ p) α

private theorem prod_slotFactor_update {m p n q : ℕ} {F : TensorSlotIdx m p n q → Type*}
    (L : ∀ s, F s → ℂ) (arg : ∀ s, F s) (s₀ : TensorSlotIdx m p n q) (a : F s₀) (c : ℂ)
    (hc : L s₀ a = c * L s₀ (arg s₀)) :
    (∏ s : TensorSlotIdx m p n q, L s (Function.update arg s₀ a s)) =
      c * ∏ s : TensorSlotIdx m p n q, L s (arg s) := by
  have hupd : (fun s ↦ L s (Function.update arg s₀ a s)) =
      Function.update (fun s ↦ L s (arg s)) s₀ (c * L s₀ (arg s₀)) := by
    funext s; by_cases hs : s = s₀; · subst hs; simp [hc]
    · simp [Function.update_of_ne hs]
  rw [hupd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
    ← Finset.mul_prod_erase Finset.univ (fun s ↦ L s (arg s)) (Finset.mem_univ s₀),
    Function.update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun s hs ↦ Function.update_of_ne (Finset.ne_of_mem_erase hs) _ _

private theorem prod_ite_eq {ι α : Type*} [Fintype ι] [DecidableEq α] (a b : ι → α) :
    (∏ r : ι, if a r = b r then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
    obtain ⟨r, hr⟩ : ∃ r, a r ≠ b r := by
      by_contra h; apply hab; funext r; by_contra hr'; exact h ⟨r, hr'⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private def mkFrameVecBasis (ℵ : MultFunc) (m n p q : ℕ)
    (V : FrameIdx ℵ → ∀ x : SimpConnAlmostAbelian ℵ, AATS ℵ x)
    (hV : ∀ j, ContMDiff 𝓘(ℂ, AAE ℵ) 𝓘(ℂ, AAE ℵ) ω (fun x ↦ tangentToModel (V j x)))
    (φ ψ : FrameIdx ℵ → SmoothComplexOneForm ℵ)
    (hφ : ∀ j, (φ j).IsOfType (almostComplexStruct ℵ) 1 0)
    (hψ : ∀ j, (ψ j).IsOfType (almostComplexStruct ℵ) 0 1)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) :
    MixedTensorField (AAE ℵ) (SimpConnAlmostAbelian ℵ) m n p q :=
  let slotFactor (y : SimpConnAlmostAbelian ℵ) (s : TensorSlotIdx m p n q) :
      TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q y s →L[ℝ] ℂ :=
    s.casesOn (fun i ↦ vecPairCLM (-Complex.I) y (V (idxI i) y))
      (fun s' ↦ s'.casesOn (fun k ↦ vecPairCLM Complex.I y (V (idxK k) y))
        (fun s'' ↦ s''.casesOn
          (fun j ↦ TauCeti.SmoothForm.degreeOneEquiv (φ (idxJ j)) y)
          (fun ℓ ↦ TauCeti.SmoothForm.degreeOneEquiv (ψ (idxL ℓ)) y)))
  { toFun := fun y ↦
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (TensorSlotIdx m p n q) ℂ).compContinuousLinearMap
        (slotFactor y)
    map_J_holoVec' := fun x i arg ↦ prod_slotFactor_update (fun s v ↦ slotFactor x s v) arg
      (Sum.inl i) _ Complex.I (by
        simpa [slotFactor, holoVecPair, sub_eq_add_neg, neg_mul] using
          holoVecPair_dualAlmostComplex x (V (idxI i) x) (arg (Sum.inl i)))
    map_J_antiVec' := fun x k arg ↦ prod_slotFactor_update (fun s v ↦ slotFactor x s v) arg
      (Sum.inr (Sum.inl k)) _ (-Complex.I) (by
        simpa [slotFactor, antiHoloVecPair] using
          antiHoloVecPair_dualAlmostComplex x (V (idxK k) x) (arg (Sum.inr (Sum.inl k))))
    map_J_holoCovec' := fun x j arg ↦ prod_slotFactor_update (fun s v ↦ slotFactor x s v) arg
      (Sum.inr (Sum.inr (Sum.inl j))) _ Complex.I (by
        dsimp only [slotFactor]
        rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
          TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]
        have hJ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (AAE ℵ)
            (SimpConnAlmostAbelian ℵ)).toEndomorphism x (arg (Sum.inr (Sum.inr (Sum.inl j)))) =
            almostComplexStruct ℵ x (arg (Sum.inr (Sum.inr (Sum.inl j)))) :=
          ofComplexManifold_aa ℵ x _
        rw [hJ]
        simpa [smul_eq_mul] using
          (TauCeti.SmoothForm.isOfType_one_zero_iff.mp (hφ (idxJ j))) x _)
    map_J_antiCovec' := fun x ℓ arg ↦ prod_slotFactor_update (fun s v ↦ slotFactor x s v) arg
      (Sum.inr (Sum.inr (Sum.inr ℓ))) _ (-Complex.I) (by
        dsimp only [slotFactor]
        rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
          TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]
        have hJ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (AAE ℵ)
            (SimpConnAlmostAbelian ℵ)).toEndomorphism x (arg (Sum.inr (Sum.inr (Sum.inr ℓ)))) =
            almostComplexStruct ℵ x (arg (Sum.inr (Sum.inr (Sum.inr ℓ)))) :=
          ofComplexManifold_aa ℵ x _
        rw [hJ]
        simpa [neg_smul, smul_eq_mul] using
          (TauCeti.SmoothForm.isOfType_zero_one_iff.mp (hψ (idxL ℓ))) x _)
    smooth' := fun x₀ ↦ by
      have hs : ∀ s : TensorSlotIdx m p n q,
          ContMDiffAt 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, TensorModelSlotSpace (AAE ℵ) m p n q s →L[ℝ] ℂ) ∞
            (fun y ↦ (slotFactor y s).comp (slotTrivMap (E := AAE ℵ)
              (M := SimpConnAlmostAbelian ℵ) (m := m) (p := p) (n := n) (q := q) x₀ y s)) x₀ := by
        rintro (i | k | j | ℓ)
        · exact contMDiffAt_modelVecPair (-Complex.I) (V (idxI i)) (hV (idxI i)) x₀
        · exact contMDiffAt_modelVecPair Complex.I (V (idxK k)) (hV (idxK k)) x₀
        · exact contMDiffAt_inCoord_degreeOne (φ (idxJ j)) x₀
        · exact contMDiffAt_inCoord_degreeOne (ψ (idxL ℓ)) x₀
      exact (contMDiffAt_compContinuousLinearMap
        (f := fun _ : SimpConnAlmostAbelian ℵ ↦
          ContinuousMultilinearMap.mkPiAlgebra ℝ (TensorSlotIdx m p n q) ℂ)
        contMDiffAt_const hs).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by ext v; rfl) }

private theorem mkFrameVecBasis_eval (ℵ : MultFunc) (m n p q : ℕ)
    (V : FrameIdx ℵ → ∀ x : SimpConnAlmostAbelian ℵ, AATS ℵ x)
    (hV : ∀ j, ContMDiff 𝓘(ℂ, AAE ℵ) 𝓘(ℂ, AAE ℵ) ω (fun x ↦ tangentToModel (V j x)))
    (φ ψ : FrameIdx ℵ → SmoothComplexOneForm ℵ)
    (hφ : ∀ j, (φ j).IsOfType (almostComplexStruct ℵ) 1 0)
    (hψ : ∀ j, (ψ j).IsOfType (almostComplexStruct ℵ) 0 1)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ)
    (arg : ∀ s, TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s) :
    (mkFrameVecBasis ℵ m n p q V hV φ ψ hφ hψ idxI idxK idxJ idxL).eval x arg =
      (∏ r : Fin m, holoVecPair x (V (idxI r) x) (arg (Sum.inl r))) *
      (∏ r : Fin p, antiHoloVecPair x (V (idxK r) x) (arg (Sum.inr (Sum.inl r)))) *
      (∏ r : Fin n, (φ (idxJ r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inl r)))]) *
      (∏ r : Fin q, (ψ (idxL r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inr r)))]) := by
  dsimp only [mkFrameVecBasis, MixedTensorField.eval]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [vecPairCLM_apply, holoVecPair, antiHoloVecPair,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, sub_eq_add_neg, neg_mul, mul_assoc]

private theorem isPullbackInvariant_mkFrameVecBasis (ℵ : MultFunc) (m n p q : ℕ)
    (f : SimpConnAlmostAbelian ℵ → SimpConnAlmostAbelian ℵ)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, AAE ℵ) 𝓘(ℂ, AAE ℵ) ∞ f)
    (V : FrameIdx ℵ → ∀ x : SimpConnAlmostAbelian ℵ, AATS ℵ x)
    (hV : ∀ j, ContMDiff 𝓘(ℂ, AAE ℵ) 𝓘(ℂ, AAE ℵ) ω (fun x ↦ tangentToModel (V j x)))
    (φ ψ : FrameIdx ℵ → SmoothComplexOneForm ℵ)
    (hφ : ∀ j, (φ j).IsOfType (almostComplexStruct ℵ) 1 0)
    (hψ : ∀ j, (ψ j).IsOfType (almostComplexStruct ℵ) 0 1)
    (hfV : ∀ j x, mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) f x (V j x) = V j (f x))
    (hfφ : ∀ j, TauCeti.SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (φ j) = φ j)
    (hfψ : ∀ j, TauCeti.SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (ψ j) = ψ j)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) :
    (mkFrameVecBasis ℵ m n p q V hV φ ψ hφ hψ idxI idxK idxJ idxL).mpullback f hf =
      mkFrameVecBasis ℵ m n p q V hV φ ψ hφ hψ idxI idxK idxJ idxL := by
  ext x arg
  simp only [MixedTensorField.toFun_apply, MixedTensorField.mpullback_eval, mkFrameVecBasis_eval]
  have hform : ∀ (η : SmoothComplexOneForm ℵ),
      TauCeti.SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff η = η →
      ∀ v : AATS ℵ x,
        η.1 (f x) ![mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) f x v] = η.1 x ![v] := fun η hη v ↦ by
    have hL := congrArg (fun θ : SmoothComplexOneForm ℵ ↦ θ.1 x ![v]) hη
    rw [TauCeti.SmoothForm.mpullback_apply] at hL
    convert hL using 2
    funext i; fin_cases i; rfl
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun r _ ↦ by
      rw [holoVecPair, holoVecPair, sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, ← neg_mul]
      exact vecPair_pullback (-Complex.I) f hf x (V (idxI r) x) (V (idxI r) (f x))
        (hfV (idxI r) x).symm (arg (Sum.inl r)))
    (Finset.prod_congr rfl fun r _ ↦
      vecPair_pullback Complex.I f hf x (V (idxK r) x) (V (idxK r) (f x))
        (hfV (idxK r) x).symm (arg (Sum.inr (Sum.inl r)))))
    (Finset.prod_congr rfl fun r _ ↦ by
      rw [mfderivEquiv_apply (hf.restrictScalars ℝ) x]
      exact hform (φ (idxJ r)) (hfφ (idxJ r)) _))
    (Finset.prod_congr rfl fun r _ ↦ by
      rw [mfderivEquiv_apply (hf.restrictScalars ℝ) x]
      exact hform (ψ (idxL r)) (hfψ (idxL r)) _)

/-- Left-invariant elementary tensor basis element
$X_{i_1} \cdots X_{i_m} \overline{X}_{k_1} \cdots \overline{X}_{k_p}
X^{j_1} \cdots X^{j_n} \overline{X}^{\ell_1} \cdots \overline{X}^{\ell_q}$. -/
def leftFrameTensorBasis (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) :
    MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q :=
  mkFrameVecBasis ℵ m n p q (leftHoloFrame ℵ) (contMDiff_leftHoloFrame_coord_complex ℵ)
    (leftHoloCoframe ℵ) (leftAntiHoloCoframe ℵ) (isOfType_leftHoloCoframe ℵ)
    (isOfType_leftAntiHoloCoframe ℵ) idxI idxK idxJ idxL

@[simp, grind =]
theorem leftFrameTensorBasis_eval (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ)
    (arg : ∀ s, TensorSlotSpace ((Fin (multDim ℵ) → ℂ) × ℂ)
      (SimpConnAlmostAbelian ℵ) m p n q x s) :
    (leftFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL).eval x arg =
      (∏ r : Fin m, holoVecPair x (leftHoloFrame ℵ (idxI r) x) (arg (Sum.inl r))) *
      (∏ r : Fin p, antiHoloVecPair x (leftHoloFrame ℵ (idxK r) x)
        (arg (Sum.inr (Sum.inl r)))) *
      (∏ r : Fin n, (leftHoloCoframe ℵ (idxJ r)).1 x
        ![arg (Sum.inr (Sum.inr (Sum.inl r)))]) *
      (∏ r : Fin q, (leftAntiHoloCoframe ℵ (idxL r)).1 x
        ![arg (Sum.inr (Sum.inr (Sum.inr r)))]) :=
  mkFrameVecBasis_eval ℵ m n p q _ _ _ _ _ _ idxI idxK idxJ idxL x arg

/-- Every elementary left-invariant frame tensor `leftFrameTensorBasis` is left-invariant. -/
theorem isLeftInvariant_leftFrameTensorBasis (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) :
    (leftFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL).IsLeftInvariant := fun g ↦
  isPullbackInvariant_mkFrameVecBasis ℵ m n p q (g * ·) (isLocalDiffeomorph_mulLeft g)
    (leftHoloFrame ℵ) (contMDiff_leftHoloFrame_coord_complex ℵ) (leftHoloCoframe ℵ)
    (leftAntiHoloCoframe ℵ) (isOfType_leftHoloCoframe ℵ) (isOfType_leftAntiHoloCoframe ℵ)
    (fun j x ↦ mfderiv_mul_left_real_leftHoloFrame ℵ j g x)
    (fun j ↦ isLeftInvariant_leftHoloCoframe ℵ j g)
    (fun j ↦ isLeftInvariant_leftAntiHoloCoframe ℵ j g) idxI idxK idxJ idxL

private def mkFrameTensorArg (ℵ : MultFunc) (m n p q : ℕ)
    (cov : FrameIdx ℵ → ∀ x : SimpConnAlmostAbelian ℵ, AATS ℵ x →L[ℝ] ℝ)
    (vec : FrameIdx ℵ → ∀ x : SimpConnAlmostAbelian ℵ, AATS ℵ x)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) :
    ∀ s, TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s :=
  fun s ↦ s.casesOn
    (motive := fun s ↦ TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
    (fun r ↦ cov (idxI r) x)
    (fun s' ↦ s'.casesOn (fun r ↦ cov (idxK r) x)
      (fun s'' ↦ s''.casesOn (fun r ↦ vec (idxJ r) x) (fun r ↦ vec (idxL r) x)))

/-- Canonical dual slot arguments `(Re X^{i'}, Re X^{k'}, X_{j'}, X_{\ell'})` for extracting
left-invariant tensor frame coefficients. -/
def leftFrameTensorArg (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) :
    ∀ s, TensorSlotSpace ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m p n q x s :=
  mkFrameTensorArg ℵ m n p q (realPartLeftHoloCoframe ℵ) (leftHoloFrame ℵ)
    idxI idxK idxJ idxL x

@[simp] theorem leftFrameTensorArg_inl (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (i : Fin m) :
    leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inl i) =
      realPartLeftHoloCoframe ℵ (idxI i) x := by rfl

@[simp] theorem leftFrameTensorArg_inr_inl (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (k : Fin p) :
    leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inr (Sum.inl k)) =
      realPartLeftHoloCoframe ℵ (idxK k) x := by rfl

@[simp] theorem leftFrameTensorArg_inr_inr_inl (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (j : Fin n) :
    leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inr (Sum.inr (Sum.inl j))) =
      leftHoloFrame ℵ (idxJ j) x := by rfl

@[simp] theorem leftFrameTensorArg_inr_inr_inr (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (ℓ : Fin q) :
    leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inr (Sum.inr (Sum.inr ℓ))) =
      leftHoloFrame ℵ (idxL ℓ) x := by rfl

@[grind =]
theorem leftFrameTensorBasis_eval_dual (ℵ : MultFunc) (m n p q : ℕ)
    (idxI idxI' : Fin m → FrameIdx ℵ) (idxK idxK' : Fin p → FrameIdx ℵ)
    (idxJ idxJ' : Fin n → FrameIdx ℵ) (idxL idxL' : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) :
    (leftFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL).eval x
        (leftFrameTensorArg ℵ m n p q idxI' idxK' idxJ' idxL' x) =
      if idxI = idxI' ∧ idxK = idxK' ∧ idxJ = idxJ' ∧ idxL = idxL' then 1 else 0 := by
  rw [leftFrameTensorBasis_eval]
  simp only [leftFrameTensorArg, mkFrameTensorArg,
    holoVecPair_leftHoloFrame_realPartLeftHoloCoframe,
    antiHoloVecPair_leftHoloFrame_realPartLeftHoloCoframe, leftHoloCoframe_apply_leftHoloFrame,
    leftAntiHoloCoframe_apply_leftHoloFrame, prod_ite_eq]
  split_ifs <;> simp_all

/-- Right-invariant elementary tensor basis element. -/
def rightFrameTensorBasis (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) :
    MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q :=
  mkFrameVecBasis ℵ m n p q (rightHoloFrame ℵ) (contMDiff_rightHoloFrame_coord_complex ℵ)
    (rightHoloCoframe ℵ) (rightAntiHoloCoframe ℵ) (isOfType_rightHoloCoframe ℵ)
    (isOfType_rightAntiHoloCoframe ℵ) idxI idxK idxJ idxL

@[simp, grind =]
theorem rightFrameTensorBasis_eval (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ)
    (arg : ∀ s, TensorSlotSpace ((Fin (multDim ℵ) → ℂ) × ℂ)
      (SimpConnAlmostAbelian ℵ) m p n q x s) :
    (rightFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL).eval x arg =
      (∏ r : Fin m, holoVecPair x (rightHoloFrame ℵ (idxI r) x) (arg (Sum.inl r))) *
      (∏ r : Fin p, antiHoloVecPair x (rightHoloFrame ℵ (idxK r) x)
        (arg (Sum.inr (Sum.inl r)))) *
      (∏ r : Fin n, (rightHoloCoframe ℵ (idxJ r)).1 x
        ![arg (Sum.inr (Sum.inr (Sum.inl r)))]) *
      (∏ r : Fin q, (rightAntiHoloCoframe ℵ (idxL r)).1 x
        ![arg (Sum.inr (Sum.inr (Sum.inr r)))]) :=
  mkFrameVecBasis_eval ℵ m n p q _ _ _ _ _ _ idxI idxK idxJ idxL x arg

/-- Every elementary right-invariant frame tensor `rightFrameTensorBasis` is right-invariant. -/
theorem isRightInvariant_rightFrameTensorBasis (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) :
    (rightFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL).IsRightInvariant := fun g ↦
  isPullbackInvariant_mkFrameVecBasis ℵ m n p q (· * g) (isLocalDiffeomorph_mulRight g)
    (rightHoloFrame ℵ) (contMDiff_rightHoloFrame_coord_complex ℵ) (rightHoloCoframe ℵ)
    (rightAntiHoloCoframe ℵ) (isOfType_rightHoloCoframe ℵ) (isOfType_rightAntiHoloCoframe ℵ)
    (fun j x ↦ mfderiv_mul_right_real_rightHoloFrame ℵ j g x)
    (fun j ↦ mpullback_mul_right_rightHoloCoframe ℵ j g)
    (fun j ↦ mpullback_mul_right_rightAntiHoloCoframe ℵ j g) idxI idxK idxJ idxL

/-- Canonical dual slot arguments for extracting right-invariant tensor frame coefficients. -/
def rightFrameTensorArg (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) :
    ∀ s, TensorSlotSpace ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m p n q x s :=
  mkFrameTensorArg ℵ m n p q (realPartRightHoloCoframe ℵ) (rightHoloFrame ℵ)
    idxI idxK idxJ idxL x

@[simp] theorem rightFrameTensorArg_inl (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (i : Fin m) :
    rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inl i) =
      realPartRightHoloCoframe ℵ (idxI i) x := by rfl

@[simp] theorem rightFrameTensorArg_inr_inl (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (k : Fin p) :
    rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inr (Sum.inl k)) =
      realPartRightHoloCoframe ℵ (idxK k) x := by rfl

@[simp] theorem rightFrameTensorArg_inr_inr_inl (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (j : Fin n) :
    rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inr (Sum.inr (Sum.inl j))) =
      rightHoloFrame ℵ (idxJ j) x := by rfl

@[simp] theorem rightFrameTensorArg_inr_inr_inr (ℵ : MultFunc) (m n p q : ℕ)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) (ℓ : Fin q) :
    rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x (Sum.inr (Sum.inr (Sum.inr ℓ))) =
      rightHoloFrame ℵ (idxL ℓ) x := by rfl

@[grind =]
theorem rightFrameTensorBasis_eval_dual (ℵ : MultFunc) (m n p q : ℕ)
    (idxI idxI' : Fin m → FrameIdx ℵ) (idxK idxK' : Fin p → FrameIdx ℵ)
    (idxJ idxJ' : Fin n → FrameIdx ℵ) (idxL idxL' : Fin q → FrameIdx ℵ)
    (x : SimpConnAlmostAbelian ℵ) :
    (rightFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL).eval x
        (rightFrameTensorArg ℵ m n p q idxI' idxK' idxJ' idxL' x) =
      if idxI = idxI' ∧ idxK = idxK' ∧ idxJ = idxJ' ∧ idxL = idxL' then 1 else 0 := by
  rw [rightFrameTensorBasis_eval]
  simp only [rightFrameTensorArg, mkFrameTensorArg,
    holoVecPair_rightHoloFrame_realPartRightHoloCoframe,
    antiHoloVecPair_rightHoloFrame_realPartRightHoloCoframe,
    rightHoloCoframe_apply_rightHoloFrame, rightAntiHoloCoframe_apply]
  have hconj : ∀ r : Fin q, conj (if idxL r = idxL' r then (1 : ℂ) else 0) =
      if idxL r = idxL' r then 1 else 0 := fun r ↦ by split_ifs <;> simp
  simp_rw [hconj, prod_ite_eq]
  split_ifs <;> simp_all

end AlmostAbelianTensors

end Papers.arxiv_2308_09203

end
