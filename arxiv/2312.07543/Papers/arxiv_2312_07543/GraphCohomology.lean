module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, "An elementary and direct
   computation of cohomology with and without a group action", arXiv:2312.07543,
   https://arxiv.org/abs/2312.07543. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2312_07543.LinearGroupAction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Cohomology of Symmetric Directed Graphs and Single-Site Formal Sums with Group Actions

This module formalizes Section 2, Examples 2.2 and 2.3 (lines 311–388) of Makiko Sasada,
*An elementary and direct computation of cohomology with and without a group action*
(`arXiv:2312.07543`), under standard Lean axioms.

For a symmetric directed graph modeled on `[Quiver V] [Quiver.HasInvolutiveReverse V]` with
directed edge type `Quiver.Total V`, we establish `0`-cochains `GraphZeroForm V`, skew-symmetric
`1`-cochains `GraphOneForm V` (wrapping `graphOneForms V`), coboundary `graphCoboundary V`,
`kerGraphCoboundaryEquiv`, Kirchhoff's potential theorem (`isClosedGraphOneForm_iff_mem_range`),
symmetric digraph automorphism actions (`IsSymmDigraphAction G V`), the `G ≅ ℤ^d` dimension and
decomposition theorems (`prop_graph`, `closed_graphOneForm_decomp`), the sharp connected-graph
criterion for general `G` (`finrank_graph_invRangeQuotient_eq_iff_of_connected`) with counterexample
(`counterexample_connected_graph_eq_not_free`), and single-site formal sums (`SiteFormalSum V S`).

## Main declarations

* `Papers.arxiv_2312_07543.reverseTotal`, `Papers.arxiv_2312_07543.GraphZeroForm`,
  `Papers.arxiv_2312_07543.graphOneForms`, `Papers.arxiv_2312_07543.GraphOneForm`,
  `Papers.arxiv_2312_07543.graphCoboundary`, `Papers.arxiv_2312_07543.kerGraphCoboundaryEquiv`,
  `Papers.arxiv_2312_07543.isClosedGraphOneForm_iff_mem_range`.
* `Papers.arxiv_2312_07543.IsSymmDigraphAction`, `Papers.arxiv_2312_07543.prop_graph`,
  `Papers.arxiv_2312_07543.closed_graphOneForm_decomp`.
* `Papers.arxiv_2312_07543.finrank_graph_invRangeQuotient_le_of_connected`,
  `Papers.arxiv_2312_07543.finrank_graph_invRangeQuotient_eq_iff_of_connected`,
  `Papers.arxiv_2312_07543.finrank_graph_invRangeQuotient_eq_of_connected_of_free`,
  `Papers.arxiv_2312_07543.counterexample_connected_graph_eq_not_free`.
* `Papers.arxiv_2312_07543.SiteFormalSum`, `Papers.arxiv_2312_07543.siteSum`,
  `Papers.arxiv_2312_07543.weightedSiteSum`,
  `Papers.arxiv_2312_07543.smul_sub_weightedSiteSum_of_shift`,
  `Papers.arxiv_2312_07543.exists_weightedSiteSum_cocycle_of_connected_free`.

## Source correspondence

* Section 2, Example 2.2 (`exm:graph`, lines 314–322): `GraphZeroForm`, `graphOneForms`,
  `GraphOneForm`, `graphCoboundary`, `kerGraphCoboundaryEquiv`, `finrank_ker_graphCoboundary`.
* Section 2, Proposition 2.1 (`prop:graph`, lines 324–356):
  `finiteDimensional_graph_invRangeQuotient`, `finrank_graph_invRangeQuotient_le`, `prop_graph`,
  `closed_graphOneForm_decomp`.
* Section 2, Proposition 2.2 (lines 359–368): `ker_graphCoboundary_le_fixedSubmodule_of_connected`,
  `finrank_graph_invRangeQuotient_le_of_connected`,
  `finrank_graph_invRangeQuotient_eq_iff_of_connected` (the sharp equivalence requiring vertex
  stabilizers to map to finite-order elements of `G^ab`),
  `finrank_graph_invRangeQuotient_eq_of_connected_of_free`, and
  `counterexample_connected_graph_eq_not_free`.
* Section 2, Example 2.3 (lines 371–388, formalizing the explicit single-site formal sum algebra
  while the external transition differential `(S^X, Φ)` of Bannai–Kametani–Sasada is left
  externally unspecified as in the source text): `SiteFormalSum`, `siteSum`, `weightedSiteSum`,
  `siteSum_mem_fixedSubmodule`, `smul_sub_weightedSiteSum_of_shift`,
  `smul_sub_weightedSiteSum_of_zeroForm`, `exists_weightedSiteSum_cocycle_of_connected_free`.
-/

public section

namespace Papers.arxiv_2312_07543

/-! ### Symmetric directed graphs, `0`-cochains, `1`-cochains, and coboundary -/

/-- Reversal of a total directed edge `e : Quiver.Total V` via `Quiver.reverse`. -/
def reverseTotal {V : Type*} [Quiver V] [Quiver.HasReverse V] (e : Quiver.Total V) :
    Quiver.Total V :=
  ⟨e.right, e.left, Quiver.reverse e.hom⟩

theorem reverseTotal_def {V : Type*} [Quiver V] [Quiver.HasReverse V] (e : Quiver.Total V) :
    reverseTotal e = ⟨e.right, e.left, Quiver.reverse e.hom⟩ := by rfl
@[simp, grind =]
theorem reverseTotal_left {V : Type*} [Quiver V] [Quiver.HasReverse V] (e : Quiver.Total V) :
    (reverseTotal e).left = e.right := by rfl
@[simp, grind =]
theorem reverseTotal_right {V : Type*} [Quiver V] [Quiver.HasReverse V] (e : Quiver.Total V) :
    (reverseTotal e).right = e.left := by rfl
@[simp, grind =]
theorem reverseTotal_mk {V : Type*} [Quiver V] [Quiver.HasReverse V] {u v : V} (h : u ⟶ v) :
    reverseTotal ⟨u, v, h⟩ = ⟨v, u, Quiver.reverse h⟩ := by rfl

/-- In a quiver with involutive arrow reversal, `reverseTotal` is involutive. -/
@[simp, grind =]
theorem reverseTotal_reverseTotal {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    (e : Quiver.Total V) : reverseTotal (reverseTotal e) = e := by
  cases e; simp [reverseTotal]

/-- Real `0`-cochains (`C^0(X)`) on a vertex type `V`, wrapped so its left group action never
collides with pointwise `Pi` scalar multiplication. -/
@[ext]
structure GraphZeroForm (V : Type*) where
  /-- Underlying real-valued function on vertices. -/
  toFun : V → ℝ

/-- Function coercion evaluating a `GraphZeroForm V` at a vertex of `V`. -/
instance instCoeFunGraphZeroForm (V : Type*) : CoeFun (GraphZeroForm V) (fun _ ↦ V → ℝ) :=
  ⟨GraphZeroForm.toFun⟩

@[simp]
theorem GraphZeroForm.mk_apply {V : Type*} (f : V → ℝ) (v : V) :
    (⟨f⟩ : GraphZeroForm V) v = f v := by rfl

/-- Additive commutative group structure on `GraphZeroForm V`. -/
instance instAddCommGroupGraphZeroForm (V : Type*) : AddCommGroup (GraphZeroForm V) where
  zero := ⟨0⟩; add f g := ⟨f.toFun + g.toFun⟩; neg f := ⟨-f.toFun⟩; sub f g := ⟨f.toFun - g.toFun⟩
  add_assoc f g h := by ext v; exact add_assoc (f v) (g v) (h v)
  zero_add f := by ext v; exact zero_add (f v)
  add_zero f := by ext v; exact add_zero (f v)
  nsmul n f := ⟨n • f.toFun⟩; zsmul n f := ⟨n • f.toFun⟩
  nsmul_zero f := by ext v; exact zero_nsmul (f v)
  nsmul_succ n f := by ext v; exact succ_nsmul (f v) n
  zsmul_zero' f := by ext v; exact zero_zsmul (f v)
  zsmul_succ' n f := by ext v; exact SubNegMonoid.zsmul_succ' n (f v)
  zsmul_neg' n f := by ext v; exact SubNegMonoid.zsmul_neg' n (f v)
  neg_add_cancel f := by ext v; exact neg_add_cancel (f v)
  add_comm f g := by ext v; exact add_comm (f v) (g v)
  sub_eq_add_neg f g := by ext v; exact sub_eq_add_neg (f v) (g v)

/-- Pointwise real scalar multiplication on `GraphZeroForm V`. -/
instance instSMulRealGraphZeroForm (V : Type*) : SMul ℝ (GraphZeroForm V) :=
  ⟨fun r f ↦ ⟨r • f.toFun⟩⟩
@[simp, grind =]
theorem GraphZeroForm.zero_apply {V : Type*} (v : V) : (0 : GraphZeroForm V) v = 0 := by rfl
@[simp, grind =]
theorem GraphZeroForm.add_apply {V : Type*} (f g : GraphZeroForm V) (v : V) :
    (f + g) v = f v + g v := by rfl
@[simp, grind =]
theorem GraphZeroForm.neg_apply {V : Type*} (f : GraphZeroForm V) (v : V) : (-f) v = -f v := by rfl
@[simp, grind =]
theorem GraphZeroForm.sub_apply {V : Type*} (f g : GraphZeroForm V) (v : V) :
    (f - g) v = f v - g v := by rfl
@[simp, grind =]
theorem GraphZeroForm.smul_apply {V : Type*} (r : ℝ) (f : GraphZeroForm V) (v : V) :
    (r • f) v = r * f v := by rfl

/-- Real vector space structure on `GraphZeroForm V`. -/
instance instModuleRealGraphZeroForm (V : Type*) : Module ℝ (GraphZeroForm V) where
  one_smul f := by ext v; exact one_mul (f v)
  zero_smul f := by ext v; exact zero_mul (f v)
  mul_smul r s f := by ext v; exact mul_assoc r s (f v)
  smul_zero r := by ext v; exact mul_zero r
  smul_add r f g := by ext v; exact mul_add r (f v) (g v)
  add_smul r s f := by ext v; exact add_mul r s (f v)

@[simp]
theorem GraphZeroForm.finset_sum_apply {V ι : Type*} (s : Finset ι) (f : ι → GraphZeroForm V)
    (v : V) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Constant `0`-cochain equal to `1` at every vertex of `V`. -/
def constOneGraphZeroForm (V : Type*) : GraphZeroForm V := ⟨fun _ ↦ 1⟩
@[simp, grind =]
theorem constOneGraphZeroForm_apply {V : Type*} (v : V) :
    constOneGraphZeroForm V v = 1 := by rfl

/-- Submodule of skew-symmetric edge functions `{w : Total V → ℝ | ∀ e, w ē = -w e}` (`C^1(X)`). -/
def graphOneForms (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V] :
    Submodule ℝ (Quiver.Total V → ℝ) where
  carrier := {w : Quiver.Total V → ℝ | ∀ e : Quiver.Total V, w (reverseTotal e) = -w e}
  add_mem' {w₁ w₂} hw₁ hw₂ e := by
    change w₁ (reverseTotal e) + w₂ (reverseTotal e) = -(w₁ e + w₂ e); rw [hw₁ e, hw₂ e, neg_add]
  zero_mem' _ := by simp
  smul_mem' r w hw e := by change r * w (reverseTotal e) = -(r * w e); rw [hw e, mul_neg]
theorem graphOneForms_def (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V] :
    (graphOneForms V : Set (Quiver.Total V → ℝ)) =
      {w : Quiver.Total V → ℝ | ∀ e : Quiver.Total V, w (reverseTotal e) = -w e} := by rfl
@[simp, grind =]
theorem mem_graphOneForms_iff {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    {w : Quiver.Total V → ℝ} :
    w ∈ graphOneForms V ↔ ∀ e : Quiver.Total V, w (reverseTotal e) = -w e := Iff.rfl
/-- Equivalent formulation `w e = -w (reverseTotal e)` of membership in `graphOneForms V`. -/
theorem mem_graphOneForms_iff_eq_neg {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    {w : Quiver.Total V → ℝ} :
    w ∈ graphOneForms V ↔ ∀ e : Quiver.Total V, w e = -w (reverseTotal e) := by
  rw [mem_graphOneForms_iff]
  refine ⟨fun h e ↦ by rw [h e, neg_neg], fun h e ↦ ?_⟩
  have he := h (reverseTotal e); rwa [reverseTotal_reverseTotal] at he

/-- Real `1`-cochains (`C^1(X)`) on a symmetric quiver `V`, wrapping `graphOneForms V`. -/
@[ext]
structure GraphOneForm (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V] where
  /-- Underlying real-valued function on directed edges `Quiver.Total V`. -/
  toFun : Quiver.Total V → ℝ
  /-- Skew-symmetry under edge reversal `w (reverseTotal e) = -w e`. -/
  mem_graphOneForms : toFun ∈ graphOneForms V

section OneFormAPI
variable {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
/-- Function coercion evaluating a `GraphOneForm V` on a directed edge `e : Quiver.Total V`. -/
instance instCoeFunGraphOneForm : CoeFun (GraphOneForm V) (fun _ ↦ Quiver.Total V → ℝ) :=
  ⟨GraphOneForm.toFun⟩
@[simp]
theorem GraphOneForm.mk_apply (w : Quiver.Total V → ℝ) (hw : w ∈ graphOneForms V)
    (e : Quiver.Total V) : (⟨w, hw⟩ : GraphOneForm V) e = w e := by rfl
@[simp, grind =]
theorem GraphOneForm.map_reverseTotal (w : GraphOneForm V) (e : Quiver.Total V) :
    w (reverseTotal e) = -w e := w.mem_graphOneForms e
/-- Additive commutative group structure on `GraphOneForm V`. -/
instance instAddCommGroupGraphOneForm : AddCommGroup (GraphOneForm V) where
  zero := ⟨0, (graphOneForms V).zero_mem⟩
  add w₁ w₂ := ⟨w₁.toFun + w₂.toFun,
    (graphOneForms V).add_mem w₁.mem_graphOneForms w₂.mem_graphOneForms⟩
  neg w := ⟨-w.toFun, (graphOneForms V).neg_mem w.mem_graphOneForms⟩
  sub w₁ w₂ := ⟨w₁.toFun - w₂.toFun,
    (graphOneForms V).sub_mem w₁.mem_graphOneForms w₂.mem_graphOneForms⟩
  add_assoc w₁ w₂ w₃ := by ext e; exact add_assoc (w₁ e) (w₂ e) (w₃ e)
  zero_add w := by ext e; exact zero_add (w e)
  add_zero w := by ext e; exact add_zero (w e)
  nsmul n w := ⟨n • w.toFun, by exact nsmul_mem w.mem_graphOneForms n⟩
  zsmul n w := ⟨n • w.toFun, by exact zsmul_mem w.mem_graphOneForms n⟩
  nsmul_zero w := by ext e; exact zero_nsmul (w e)
  nsmul_succ n w := by ext e; exact succ_nsmul (w e) n
  zsmul_zero' w := by ext e; exact zero_zsmul (w e)
  zsmul_succ' n w := by ext e; exact SubNegMonoid.zsmul_succ' n (w e)
  zsmul_neg' n w := by ext e; exact SubNegMonoid.zsmul_neg' n (w e)
  neg_add_cancel w := by ext e; exact neg_add_cancel (w e)
  add_comm w₁ w₂ := by ext e; exact add_comm (w₁ e) (w₂ e)
  sub_eq_add_neg w₁ w₂ := by ext e; exact sub_eq_add_neg (w₁ e) (w₂ e)
/-- Real scalar multiplication on `GraphOneForm V`. -/
instance instSMulRealGraphOneForm : SMul ℝ (GraphOneForm V) :=
  ⟨fun r w ↦ ⟨r • w.toFun, (graphOneForms V).smul_mem r w.mem_graphOneForms⟩⟩
@[simp, grind =]
theorem GraphOneForm.zero_apply (e : Quiver.Total V) : (0 : GraphOneForm V) e = 0 := by rfl
@[simp, grind =]
theorem GraphOneForm.add_apply (w₁ w₂ : GraphOneForm V) (e : Quiver.Total V) :
    (w₁ + w₂) e = w₁ e + w₂ e := by rfl
@[simp, grind =]
theorem GraphOneForm.neg_apply (w : GraphOneForm V) (e : Quiver.Total V) : (-w) e = -w e := by rfl
@[simp, grind =]
theorem GraphOneForm.sub_apply (w₁ w₂ : GraphOneForm V) (e : Quiver.Total V) :
    (w₁ - w₂) e = w₁ e - w₂ e := by rfl
@[simp, grind =]
theorem GraphOneForm.smul_apply (r : ℝ) (w : GraphOneForm V) (e : Quiver.Total V) :
    (r • w) e = r * w e := by rfl
/-- Real vector space structure on `GraphOneForm V`. -/
instance instModuleRealGraphOneForm : Module ℝ (GraphOneForm V) where
  one_smul w := by ext e; exact one_mul (w e)
  zero_smul w := by ext e; exact zero_mul (w e)
  mul_smul r s w := by ext e; exact mul_assoc r s (w e)
  smul_zero r := by ext e; exact mul_zero r
  smul_add r w₁ w₂ := by ext e; exact mul_add r (w₁ e) (w₂ e)
  add_smul r s w := by ext e; exact add_mul r s (w e)
end OneFormAPI

/-- Canonical `ℝ`-linear equivalence between `GraphOneForm V` and `↥(graphOneForms V)`. -/
def graphOneFormEquiv (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V] :
    GraphOneForm V ≃ₗ[ℝ] ↥(graphOneForms V) where
  toFun w := ⟨w.toFun, w.mem_graphOneForms⟩; invFun w := ⟨w.1, w.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- The graph coboundary `π : C^0(X) →ₗ[ℝ] C^1(X)` sending `f` to `e ↦ f e.right - f e.left`. -/
def graphCoboundary (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V] :
    GraphZeroForm V →ₗ[ℝ] GraphOneForm V where
  toFun f := { toFun := fun e ↦ f e.right - f e.left
               mem_graphOneForms := by rw [mem_graphOneForms_iff]; intro e; simp [reverseTotal] }
  map_add' f g := by ext e; simp [add_sub_add_comm]
  map_smul' r f := by ext e; simp [mul_sub]

@[simp, grind =]
theorem graphCoboundary_apply {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    (f : GraphZeroForm V) (e : Quiver.Total V) :
    graphCoboundary V f e = f e.right - f e.left := by rfl
@[simp, grind =]
theorem coe_graphCoboundary_apply {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    (f : GraphZeroForm V) (e : Quiver.Total V) :
    (graphOneFormEquiv V (graphCoboundary V f)).1 e = f e.right - f e.left := by rfl

/-! ### Connected components, `ker (graphCoboundary V)`, and Kirchhoff's potential theorem -/

private theorem weaklyConnectedComponent_mk_eq_iff_nonempty_path {W : Type*} [Quiver W]
    [Quiver.HasReverse W] {u v : W} :
    Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v ↔
      Nonempty (Quiver.Path u v) := by
  rw [Quiver.WeaklyConnectedComponent.eq]
  exact ⟨fun ⟨p⟩ ↦ ⟨(Quiver.Symmetrify.lift (Prefunctor.id W)).mapPath p⟩,
    fun ⟨p⟩ ↦ ⟨Quiver.Symmetrify.of.mapPath p⟩⟩

/-- A `0`-cochain `f` lies in `ker (graphCoboundary V)` iff `f` is constant on each weakly
connected component of `V`. -/
theorem mem_ker_graphCoboundary_iff {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    {f : GraphZeroForm V} :
    f ∈ LinearMap.ker (graphCoboundary V) ↔
      ∀ u v : V,
        Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v →
          f u = f v := by
  rw [LinearMap.mem_ker, GraphOneForm.ext_iff, funext_iff]
  refine ⟨fun hf u v huv ↦ ?_, fun h e ↦ ?_⟩
  · obtain ⟨p⟩ := weaklyConnectedComponent_mk_eq_iff_nonempty_path.mp huv
    clear huv
    induction p with
    | nil => rfl
    | @cons b c _ edge ih =>
        have hstep : f c - f b = 0 := hf ⟨b, c, edge⟩
        rw [ih, sub_eq_zero.mp hstep]
  · have heq :
        Quiver.WeaklyConnectedComponent.mk e.left = Quiver.WeaklyConnectedComponent.mk e.right :=
      weaklyConnectedComponent_mk_eq_iff_nonempty_path.mpr ⟨e.hom.toPath⟩
    change f e.right - f e.left = 0; rw [h e.left e.right heq, sub_self]

/-- Canonical `ℝ`-linear isomorphism identifying `ker (graphCoboundary V)` with real-valued
functions on `Quiver.WeaklyConnectedComponent V`. -/
def kerGraphCoboundaryEquiv (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V] :
    ↥(LinearMap.ker (graphCoboundary V)) ≃ₗ[ℝ] (Quiver.WeaklyConnectedComponent V → ℝ) where
  toFun f := Quotient.lift f.1.toFun fun u v huv ↦
    mem_ker_graphCoboundary_iff.mp f.2 u v (Quotient.sound huv)
  invFun φ := ⟨⟨fun v ↦ φ (Quiver.WeaklyConnectedComponent.mk v)⟩,
    mem_ker_graphCoboundary_iff.mpr fun _ _ h ↦ congrArg φ h⟩
  left_inv _ := by rfl
  right_inv _ := by funext c; refine Quotient.inductionOn c fun _ ↦ rfl
  map_add' _ _ := by funext c; refine Quotient.inductionOn c fun _ ↦ rfl
  map_smul' _ _ := by funext c; refine Quotient.inductionOn c fun _ ↦ rfl
@[simp, grind =]
theorem kerGraphCoboundaryEquiv_mk {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    (f : ↥(LinearMap.ker (graphCoboundary V))) (v : V) :
    kerGraphCoboundaryEquiv V f (Quiver.WeaklyConnectedComponent.mk v) = f.1 v := by rfl
@[simp, grind =]
theorem kerGraphCoboundaryEquiv_symm_apply {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    (φ : Quiver.WeaklyConnectedComponent V → ℝ) (v : V) :
    ((kerGraphCoboundaryEquiv V).symm φ : GraphZeroForm V) v =
      φ (Quiver.WeaklyConnectedComponent.mk v) := by rfl

/-- Finite-dimensionality of `ker (graphCoboundary V)` when `WeaklyConnectedComponent V` is finite.
-/
instance instFiniteDimensionalKerGraphCoboundary (V : Type*) [Quiver V]
    [Quiver.HasInvolutiveReverse V] [Finite (Quiver.WeaklyConnectedComponent V)] :
    FiniteDimensional ℝ (LinearMap.ker (graphCoboundary V)) :=
  (kerGraphCoboundaryEquiv V).symm.finiteDimensional
/-- The dimension of `ker (graphCoboundary V)` equals `Nat.card (WeaklyConnectedComponent V)`. -/
theorem finrank_ker_graphCoboundary (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V]
    [Finite (Quiver.WeaklyConnectedComponent V)] :
    Module.finrank ℝ (LinearMap.ker (graphCoboundary V)) =
      Nat.card (Quiver.WeaklyConnectedComponent V) := by
  cases nonempty_fintype (Quiver.WeaklyConnectedComponent V)
  rw [(kerGraphCoboundaryEquiv V).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- Indicator `0`-cochain `1_{V_c}` of a weakly connected component `c` of `V`. -/
noncomputable def componentIndicator (V : Type*) [Quiver V]
    (c : Quiver.WeaklyConnectedComponent V) : GraphZeroForm V :=
  ⟨fun v ↦ by classical exact if Quiver.WeaklyConnectedComponent.mk v = c then 1 else 0⟩
theorem componentIndicator_apply_eq {W : Type*} [Quiver W]
    {c : Quiver.WeaklyConnectedComponent W} {v : W}
    (hv : Quiver.WeaklyConnectedComponent.mk v = c) :
    componentIndicator W c v = 1 := by classical simp [componentIndicator, hv]
theorem componentIndicator_apply_ne {W : Type*} [Quiver W]
    {c : Quiver.WeaklyConnectedComponent W} {v : W}
    (hv : Quiver.WeaklyConnectedComponent.mk v ≠ c) :
    componentIndicator W c v = 0 := by classical simp [componentIndicator, hv]

section PathAndPotential
variable {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
/-- Every component indicator `componentIndicator V c` lies in `ker (graphCoboundary V)`. -/
theorem componentIndicator_mem_ker (c : Quiver.WeaklyConnectedComponent V) :
    componentIndicator V c ∈ LinearMap.ker (graphCoboundary V) := by
  rw [mem_ker_graphCoboundary_iff]; intro u v huv
  by_cases hc : Quiver.WeaklyConnectedComponent.mk v = c
  · rw [componentIndicator_apply_eq (huv.trans hc), componentIndicator_apply_eq hc]
  · rw [componentIndicator_apply_ne (fun hu ↦ hc (huv.symm.trans hu)),
      componentIndicator_apply_ne hc]

/-- Basis `{1_{V_k}}_{k ∈ Fin m}` of `ker (graphCoboundary V)` for an enumeration `eComp`. -/
noncomputable def kerGraphCoboundaryBasis {m : ℕ}
    (eComp : Fin m ≃ Quiver.WeaklyConnectedComponent V) :
    Module.Basis (Fin m) ℝ (LinearMap.ker (graphCoboundary V)) :=
  let ePi : (Fin m → ℝ) ≃ₗ[ℝ] (Quiver.WeaklyConnectedComponent V → ℝ) :=
    { toFun := fun a c ↦ a (eComp.symm c), invFun := fun φ k ↦ φ (eComp k)
      left_inv := fun a ↦ funext fun k ↦ congrArg a (eComp.symm_apply_apply k)
      right_inv := fun φ ↦ funext fun c ↦ congrArg φ (eComp.apply_symm_apply c)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (Pi.basisFun ℝ (Fin m)).map (ePi.trans (kerGraphCoboundaryEquiv V).symm)

@[simp]
theorem coe_kerGraphCoboundaryBasis {m : ℕ} (eComp : Fin m ≃ Quiver.WeaklyConnectedComponent V)
    (k : Fin m) :
    (kerGraphCoboundaryBasis eComp k : GraphZeroForm V) = componentIndicator V (eComp k) := by
  ext v
  simp only [kerGraphCoboundaryBasis, Module.Basis.map_apply, LinearEquiv.trans_apply,
    kerGraphCoboundaryEquiv_symm_apply, Pi.basisFun_apply]
  change Pi.single (M := fun _ : Fin m ↦ ℝ) k (1 : ℝ)
      (eComp.symm (Quiver.WeaklyConnectedComponent.mk v)) =
    componentIndicator V (eComp k) v
  by_cases hv : Quiver.WeaklyConnectedComponent.mk v = eComp k
  · rw [componentIndicator_apply_eq hv, hv, eComp.symm_apply_apply, Pi.single_eq_same]
  · rw [componentIndicator_apply_ne hv]
    exact Pi.single_eq_of_ne (fun h ↦ hv (by rw [← h, eComp.apply_symm_apply])) 1

/-- Sum of a `1`-cochain `w : GraphOneForm V` along the directed edges of a quiver path `p`. -/
def graphPathSum (w : GraphOneForm V) : ∀ {u v : V}, Quiver.Path u v → ℝ
  | _, _, .nil => 0
  | _, _, @Quiver.Path.cons _ _ _ b c p e => graphPathSum w p + w ⟨b, c, e⟩

@[simp, grind =]
theorem graphPathSum_nil (w : GraphOneForm V) (u : V) :
    graphPathSum w (Quiver.Path.nil : Quiver.Path u u) = 0 := by simp [graphPathSum]
@[simp, grind =]
theorem graphPathSum_cons (w : GraphOneForm V) {a b c : V} (p : Quiver.Path a b) (e : b ⟶ c) :
    graphPathSum w (p.cons e) = graphPathSum w p + w ⟨b, c, e⟩ := by simp [graphPathSum]
@[simp, grind =]
theorem graphPathSum_toPath (w : GraphOneForm V) {a b : V} (e : a ⟶ b) :
    graphPathSum w e.toPath = w ⟨a, b, e⟩ := by simp [Quiver.Hom.toPath]

@[simp, grind =]
theorem graphPathSum_comp (w : GraphOneForm V) {a b c : V} (p : Quiver.Path a b)
    (q : Quiver.Path b c) :
    graphPathSum w (p.comp q) = graphPathSum w p + graphPathSum w q := by
  induction q with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =]
theorem graphPathSum_reverse (w : GraphOneForm V) {a b : V} (p : Quiver.Path a b) :
    graphPathSum w p.reverse = -graphPathSum w p := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
      rw [Quiver.Path.reverse, graphPathSum_comp, graphPathSum_toPath, graphPathSum_cons, ih]
      have hrev : w ⟨c, b, Quiver.reverse e⟩ = -w ⟨b, c, e⟩ := w.map_reverseTotal ⟨b, c, e⟩
      rw [hrev]; ring

@[simp, grind =]
theorem graphPathSum_graphCoboundary (f : GraphZeroForm V) {u v : V} (p : Quiver.Path u v) :
    graphPathSum (graphCoboundary V f) p = f v - f u := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- A `1`-cochain `w : GraphOneForm V` is closed if its path sum vanishes around every closed
directed path in `V`. -/
def IsClosedGraphOneForm (w : GraphOneForm V) : Prop :=
  ∀ (v : V) (p : Quiver.Path v v), graphPathSum w p = 0

theorem isClosedGraphOneForm_def (w : GraphOneForm V) :
    IsClosedGraphOneForm w ↔ ∀ (v : V) (p : Quiver.Path v v), graphPathSum w p = 0 := Iff.rfl

/-- Path-independence of `graphPathSum w` for any closed `1`-cochain `w`. -/
theorem IsClosedGraphOneForm.graphPathSum_eq {w : GraphOneForm V} (hw : IsClosedGraphOneForm w)
    {u v : V} (p₁ p₂ : Quiver.Path u v) :
    graphPathSum w p₁ = graphPathSum w p₂ := by
  have hloop := hw u (p₁.comp p₂.reverse)
  rw [graphPathSum_comp, graphPathSum_reverse] at hloop
  exact add_neg_eq_zero.mp hloop

/-- Kirchhoff's potential theorem: `w : GraphOneForm V` is closed iff it lies in
`LinearMap.range (graphCoboundary V)`. -/
theorem isClosedGraphOneForm_iff_mem_range {w : GraphOneForm V} :
    IsClosedGraphOneForm w ↔ w ∈ LinearMap.range (graphCoboundary V) := by
  refine ⟨fun hw ↦ ?_, fun ⟨f, hf⟩ v p ↦ by rw [← hf, graphPathSum_graphCoboundary, sub_self]⟩
  classical
  let pot : Quiver.WeaklyConnectedComponent V → V → ℝ := fun c v ↦
    if h : Nonempty (Quiver.Path (Quotient.out c) v) then graphPathSum w (Classical.choice h) else 0
  refine ⟨⟨fun v ↦ pot (Quiver.WeaklyConnectedComponent.mk v) v⟩, ?_⟩
  ext ⟨u, v, e⟩
  change pot (Quiver.WeaklyConnectedComponent.mk v) v -
      pot (Quiver.WeaklyConnectedComponent.mk u) u = w ⟨u, v, e⟩
  have hc : Quiver.WeaklyConnectedComponent.mk v = Quiver.WeaklyConnectedComponent.mk u :=
    (weaklyConnectedComponent_mk_eq_iff_nonempty_path.mpr ⟨e.toPath⟩).symm
  rw [hc]
  have hu : Nonempty (Quiver.Path (Quotient.out (Quiver.WeaklyConnectedComponent.mk u)) u) :=
    weaklyConnectedComponent_mk_eq_iff_nonempty_path.mp (Quotient.out_eq _)
  have hv : Nonempty (Quiver.Path (Quotient.out (Quiver.WeaklyConnectedComponent.mk u)) v) :=
    ⟨(Classical.choice hu).cons e⟩
  have hpot_u : pot (Quiver.WeaklyConnectedComponent.mk u) u =
      graphPathSum w (Classical.choice hu) := by dsimp only [pot]; split_ifs; rfl
  have hpot_v : pot (Quiver.WeaklyConnectedComponent.mk u) v =
      graphPathSum w (Classical.choice hv) := by dsimp only [pot]; split_ifs; rfl
  rw [hpot_u, hpot_v, hw.graphPathSum_eq (Classical.choice hv) ((Classical.choice hu).cons e),
    graphPathSum_cons, add_sub_cancel_left]

end PathAndPotential

/-! ### Group actions by symmetric digraph automorphisms and induced cochain actions -/

/-- Compatibility mixin asserting that `G` acts on `V` and `Quiver.Total V` by symmetric digraph
automorphisms. -/
class IsSymmDigraphAction (G V : Type*) [Group G] [Quiver V] [Quiver.HasInvolutiveReverse V]
    [MulAction G V] [MulAction G (Quiver.Total V)] : Prop where
  /-- Graph automorphisms preserve edge origins. -/
  smul_left : ∀ (g : G) (e : Quiver.Total V), (g • e).left = g • e.left
  /-- Graph automorphisms preserve edge targets. -/
  smul_right : ∀ (g : G) (e : Quiver.Total V), (g • e).right = g • e.right
  /-- Graph automorphisms commute with edge reversal. -/
  smul_reverseTotal : ∀ (g : G) (e : Quiver.Total V),
    g • reverseTotal e = reverseTotal (g • e)

/-- Induced left linear `G`-action on `GraphZeroForm V` defined by `(g • f) v = f (g⁻¹ • v)`. -/
instance instDistribMulActionGraphZeroForm {G V : Type*} [Group G] [MulAction G V] :
    DistribMulAction G (GraphZeroForm V) where
  smul g f := ⟨fun v ↦ f (g⁻¹ • v)⟩
  one_smul f := by ext v; change f (1⁻¹ • v) = f v; simp
  mul_smul g₁ g₂ f := by ext v; change f ((g₁ * g₂)⁻¹ • v) = f (g₂⁻¹ • (g₁⁻¹ • v)); simp [mul_smul]
  smul_zero _ := by ext v; rfl
  smul_add _ _ _ := by ext v; rfl

@[simp, grind =]
theorem GraphZeroForm.smul_group_apply {G V : Type*} [Group G] [MulAction G V]
    (g : G) (f : GraphZeroForm V) (v : V) : (g • f) v = f (g⁻¹ • v) := by rfl

/-- Commutativity of the `G`-action and `ℝ`-scalar multiplication on `GraphZeroForm V`. -/
instance instSMulCommClassGraphZeroForm {G V : Type*} [Group G] [MulAction G V] :
    SMulCommClass G ℝ (GraphZeroForm V) where
  smul_comm _ _ _ := by ext _; rfl

/-- `ker (graphCoboundary W) ≤ fixedSubmodule H (GraphZeroForm W)` holds iff `H` preserves each
weakly connected component of `W`. -/
theorem ker_graphCoboundary_le_fixedSubmodule_iff {H W : Type*} [Group H] [Quiver W]
    [Quiver.HasInvolutiveReverse W] [MulAction H W] :
    LinearMap.ker (graphCoboundary W) ≤ fixedSubmodule H (GraphZeroForm W) ↔
      ∀ (v : W) (g : H),
        Quiver.WeaklyConnectedComponent.mk (g • v) = Quiver.WeaklyConnectedComponent.mk v := by
  refine ⟨fun hker v g ↦ ?_, fun hcomp f hf ↦ ?_⟩
  · have hind := hker (componentIndicator_mem_ker (Quiver.WeaklyConnectedComponent.mk v))
    rw [mem_fixedSubmodule_iff] at hind
    have hval := congrArg (fun φ : GraphZeroForm W ↦ φ v) (hind g⁻¹)
    simp only [GraphZeroForm.smul_group_apply, inv_inv, componentIndicator_apply_eq rfl] at hval
    by_contra hne
    rw [componentIndicator_apply_ne hne] at hval
    exact zero_ne_one hval
  · rw [mem_fixedSubmodule_iff]; intro g; ext v
    exact mem_ker_graphCoboundary_iff.mp hf (g⁻¹ • v) v (hcomp v g⁻¹)

section GroupActionInstances

variable {G V : Type*} [Group G] [Quiver V] [Quiver.HasInvolutiveReverse V]
  [MulAction G V] [MulAction G (Quiver.Total V)] [IsSymmDigraphAction G V]

private theorem nonempty_path_smul (g : G) {u v : V} (p : Quiver.Path u v) :
    Nonempty (Quiver.Path (g • u) (g • v)) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons b c _ h ih =>
      obtain ⟨q'⟩ := ih
      let e : Quiver.Total V := ⟨b, c, h⟩
      exact ⟨q'.cons (Quiver.homOfEq (g • e).hom (IsSymmDigraphAction.smul_left g e)
        (IsSymmDigraphAction.smul_right g e))⟩

/-- Action of a symmetric digraph automorphism group `G` on `Quiver.WeaklyConnectedComponent V`. -/
instance instMulActionWeaklyConnectedComponent :
    MulAction G (Quiver.WeaklyConnectedComponent V) where
  smul g :=
    Quotient.map' (fun v ↦ g • v) fun u v huv ↦ by
      change Nonempty (@Quiver.Path (Quiver.Symmetrify V) _ (g • u) (g • v))
      rw [← Quiver.WeaklyConnectedComponent.eq, weaklyConnectedComponent_mk_eq_iff_nonempty_path]
      obtain ⟨p⟩ := weaklyConnectedComponent_mk_eq_iff_nonempty_path.mp (Quotient.sound huv)
      exact nonempty_path_smul g p
  one_smul c :=
    Quotient.inductionOn c fun v ↦ congrArg Quiver.WeaklyConnectedComponent.mk (one_smul G v)
  mul_smul g₁ g₂ c :=
    Quotient.inductionOn c fun v ↦ congrArg Quiver.WeaklyConnectedComponent.mk (mul_smul g₁ g₂ v)

@[simp, grind =]
theorem smul_weaklyConnectedComponent_mk (g : G) (v : V) :
    g • Quiver.WeaklyConnectedComponent.mk v = Quiver.WeaklyConnectedComponent.mk (g • v) := by rfl

/-- Induced left linear `G`-action on `GraphOneForm V` defined by `(g • w) e = w (g⁻¹ • e)`. -/
instance instDistribMulActionGraphOneForm : DistribMulAction G (GraphOneForm V) where
  smul g w :=
    { toFun := fun e ↦ w (g⁻¹ • e)
      mem_graphOneForms := by
        rw [mem_graphOneForms_iff]
        intro e; rw [IsSymmDigraphAction.smul_reverseTotal, w.map_reverseTotal] }
  one_smul w := by ext e; change w (1⁻¹ • e) = w e; simp
  mul_smul g₁ g₂ w := by
    ext e; change w ((g₁ * g₂)⁻¹ • e) = w (g₂⁻¹ • (g₁⁻¹ • e)); simp [mul_smul]
  smul_zero _ := by ext e; rfl
  smul_add _ _ _ := by ext e; rfl

@[simp, grind =]
theorem GraphOneForm.smul_group_apply (g : G) (w : GraphOneForm V) (e : Quiver.Total V) :
    (g • w) e = w (g⁻¹ • e) := by rfl

/-- Commutativity of the `G`-action and `ℝ`-scalar multiplication on `GraphOneForm V`. -/
instance instSMulCommClassGraphOneForm : SMulCommClass G ℝ (GraphOneForm V) where
  smul_comm _ _ _ := by ext _; rfl

end GroupActionInstances

/-- `graphCoboundary V` is `G`-equivariant under any symmetric digraph action. -/
theorem graphCoboundary_smul (V : Type*) {G : Type*} [Group G] [Quiver V]
    [Quiver.HasInvolutiveReverse V] [MulAction G V] [MulAction G (Quiver.Total V)]
    [IsSymmDigraphAction G V] (g : G) (f : GraphZeroForm V) :
    graphCoboundary V (g • f) = g • graphCoboundary V f := by
  ext e; simp [IsSymmDigraphAction.smul_left, IsSymmDigraphAction.smul_right]

/-! ### Free abelian group actions `G ≅ ℤ^d` on graphs with finitely many components -/

private def orbitSetoid (G V : Type*) [Group G] [MulAction G V] : Setoid V where
  r u v := ∃ g : G, g • v = u
  iseqv :=
    { refl := fun u ↦ ⟨1, one_smul G u⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
      trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ * g₂, by rw [mul_smul, h₂, h₁]⟩ }

private noncomputable def orbitBasepoint (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (v : V) : V :=
  Quotient.out (Quotient.mk (orbitSetoid G V) v)

private theorem orbitBasepoint_smul (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (g : G) (v : V) : orbitBasepoint G (g • v) = orbitBasepoint G v :=
  congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)

private theorem exists_smul_orbitBasepoint (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (v : V) : ∃ g : G, g • orbitBasepoint G v = v :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid G V) v)).symm

private noncomputable def orbitLift {H W : Type*} [Group H] [MulAction H W] {d : ℕ}
    (φ : H →* Multiplicative (Fin d → ℤ)) (j : Fin d) (v : W) : ℝ :=
  -((Multiplicative.toAdd (φ (Classical.choose (exists_smul_orbitBasepoint H v))) j : ℤ) : ℝ)

private theorem orbitLift_inv_smul_sub {H W : Type*} [Group H] [MulAction H W] {d : ℕ}
    (φ : H →* Multiplicative (Fin d → ℤ))
    (hker_stab : ∀ (h : H) (u : W), h • u = u → φ h = 1)
    (x : H) (j : Fin d) (v : W) :
    orbitLift φ j (x⁻¹ • v) - orbitLift φ j v = (Multiplicative.toAdd (φ x) j : ℝ) := by
  let hv := Classical.choose (exists_smul_orbitBasepoint H v)
  have hhv : hv • orbitBasepoint H v = v :=
    Classical.choose_spec (exists_smul_orbitBasepoint H v)
  let hw := Classical.choose (exists_smul_orbitBasepoint H (x⁻¹ • v))
  have hhw : hw • orbitBasepoint H (x⁻¹ • v) = x⁻¹ • v :=
    Classical.choose_spec (exists_smul_orbitBasepoint H (x⁻¹ • v))
  rw [orbitBasepoint_smul] at hhw
  have hstab : ((x⁻¹ * hv)⁻¹ * hw) • orbitBasepoint H v = orbitBasepoint H v := by
    rw [mul_smul, hhw, inv_smul_eq_iff, mul_smul, hhv]
  have hφ1 := hker_stab _ _ hstab
  rw [map_mul, map_inv, inv_mul_eq_one] at hφ1
  dsimp only [orbitLift]
  change -((Multiplicative.toAdd (φ hw) j : ℤ) : ℝ) -
      (-((Multiplicative.toAdd (φ hv) j : ℤ) : ℝ)) =
    (Multiplicative.toAdd (φ x) j : ℝ)
  rw [← hφ1, map_mul, map_inv, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]
  push_cast; ring

private theorem coord_eq_zero_of_smul_fix {G V : Type*} [Group G] [Quiver V]
    [Quiver.HasInvolutiveReverse V] [MulAction G V] [MulAction G (Quiver.Total V)]
    [IsSymmDigraphAction G V]
    (hker : LinearMap.ker (graphCoboundary V) ≤ fixedSubmodule G (GraphZeroForm V))
    {d : ℕ} (g : Fin d → G) (c : Fin d → ℤ) {x : G} {v : V} (hxv : x • v = v)
    {f b₀ : GraphZeroForm V} (hf_pre : f ∈ preimageInv G (graphCoboundary V))
    (hx_smul : x • f = ((List.finRange d).map fun i ↦ g i ^ c i).prod • f) (j : Fin d)
    (hf_delta : ∀ i : Fin d, g i • f - f = if i = j then b₀ else 0) (hb₀ : b₀ v = 1) :
    c j = 0 := by
  have hprod := list_prod_zpow_smul_sub_of_mem_preimageInv (graphCoboundary_smul V) hker
    hf_pre (List.finRange d) g c
  rw [← hx_smul] at hprod
  have heval := congrArg (fun φ : GraphZeroForm V ↦ φ v) hprod
  have hinv_v : x⁻¹ • v = v := by rw [inv_smul_eq_iff, hxv]
  have hlhs : (x • f - f) v = 0 := by
    rw [GraphZeroForm.sub_apply, GraphZeroForm.smul_group_apply, hinv_v, sub_self]
  rw [hlhs] at heval
  have hrhs : (((List.finRange d).map fun i ↦ c i • (g i • f - f)).sum) v = (c j : ℝ) := by
    rw [← Fin.sum_univ_def, GraphZeroForm.finset_sum_apply]
    have hterm : ∀ i : Fin d, (c i • (g i • f - f)) v = if i = j then (c i : ℝ) else 0 :=
      fun i ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ, hf_delta i, GraphZeroForm.smul_apply]
        split_ifs
        · rw [hb₀, mul_one]
        · rw [GraphZeroForm.zero_apply, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hrhs] at heval
  exact Int.cast_eq_zero.mp heval.symm

private def zdGenerators {G : Type*} [Group G] {d : ℕ} (eG : G ≃* Multiplicative (Fin d → ℤ)) :
    Fin d → G :=
  fun i ↦ eG.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))

private theorem zdGenerators_prod_zpow {G : Type*} [Group G] {d : ℕ}
    (eG : G ≃* Multiplicative (Fin d → ℤ)) (x : G) :
    ((List.finRange d).map fun i ↦ zdGenerators eG i ^ Multiplicative.toAdd (eG x) i).prod = x := by
  apply eG.injective; apply Multiplicative.toAdd.injective
  rw [map_list_prod, List.map_map, ← Fin.prod_univ_def, toAdd_prod]
  ext j; simp [zdGenerators, Finset.sum_apply, Pi.single_apply]

private theorem closure_range_zdGenerators {G : Type*} [Group G] {d : ℕ}
    (eG : G ≃* Multiplicative (Fin d → ℤ)) :
    Subgroup.closure (Set.range (zdGenerators eG)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [← zdGenerators_prod_zpow eG x]
  refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨i, -, rfl⟩
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

/-- Explicit Kronecker-delta `0`-cochain lifts `f_{j,k} : GraphZeroForm W` from orbit basepoints. -/
noncomputable def zdGraphCocycleLifts {H W : Type*} [Group H] [Quiver W] [MulAction H W]
    {d m : ℕ} (eG : H ≃* Multiplicative (Fin d → ℤ))
    (eComp : Fin m ≃ Quiver.WeaklyConnectedComponent W) :
    Fin d → Fin m → GraphZeroForm W :=
  fun j k ↦ ⟨fun v ↦ orbitLift eG.toMonoidHom j v * componentIndicator W (eComp k) v⟩

/-- When `H` acts freely and preserves connected components, `zdGraphCocycleLifts` satisfies
`(g_i - id) f_{j,k} = δ_{i,j} 1_{V_k}` for the standard `ℤ^d` generators transported along `eG`. -/
theorem zdGraphCocycleLifts_smul_sub {H W : Type*} [Group H] [Quiver W] [MulAction H W]
    {d m : ℕ} (eG : H ≃* Multiplicative (Fin d → ℤ))
    (eComp : Fin m ≃ Quiver.WeaklyConnectedComponent W)
    (hfree : ∀ (g : H) (v : W), g • v = v → g = 1)
    (hcomp : ∀ (v : W) (g : H),
      Quiver.WeaklyConnectedComponent.mk (g • v) = Quiver.WeaklyConnectedComponent.mk v)
    (i j : Fin d) (k : Fin m) :
    eG.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) • zdGraphCocycleLifts eG eComp j k -
        zdGraphCocycleLifts eG eComp j k =
      if i = j then componentIndicator W (eComp k) else 0 := by
  let gi : H := eG.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  ext v
  have hind_eq :
      componentIndicator W (eComp k) (gi⁻¹ • v) = componentIndicator W (eComp k) v := by
    have hmk := hcomp v gi⁻¹
    by_cases hc : Quiver.WeaklyConnectedComponent.mk v = eComp k
    · rw [componentIndicator_apply_eq (hmk.trans hc), componentIndicator_apply_eq hc]
    · rw [componentIndicator_apply_ne (fun h ↦ hc (hmk.symm.trans h)),
        componentIndicator_apply_ne hc]
  have horb := orbitLift_inv_smul_sub eG.toMonoidHom
    (fun h u hhu ↦ by rw [hfree h u hhu, map_one]) gi j v
  change orbitLift eG.toMonoidHom j (gi⁻¹ • v) * componentIndicator W (eComp k) (gi⁻¹ • v) -
    orbitLift eG.toMonoidHom j v * componentIndicator W (eComp k) v =
    (if i = j then componentIndicator W (eComp k) else 0) v
  rw [hind_eq, ← sub_mul, horb]
  simp only [MulEquiv.coe_toMonoidHom, gi, MulEquiv.apply_symm_apply, toAdd_ofAdd, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]

section FreeAbelianGraph

variable {G V : Type*} [Group G] [Quiver V] [Quiver.HasInvolutiveReverse V]
  [MulAction G V] [MulAction G (Quiver.Total V)] [IsSymmDigraphAction G V]

/-- Finite-dimensionality of `invRangeQuotient G (graphCoboundary V)` for `G ≅ ℤ^d`. -/
theorem finiteDimensional_graph_invRangeQuotient [Finite (Quiver.WeaklyConnectedComponent V)]
    {d : ℕ} (eG : G ≃* Multiplicative (Fin d → ℤ)) :
    FiniteDimensional ℝ (invRangeQuotient G (graphCoboundary V)) :=
  finiteDimensional_invRangeQuotient (graphCoboundary_smul V) (zdGenerators eG)
    (closure_range_zdGenerators eG)

/-- Upper bound `dim_ℝ (π(U)^G / π(U^G)) ≤ d * m` for `G ≃* Multiplicative (Fin d → ℤ)`. -/
theorem finrank_graph_invRangeQuotient_le [Finite (Quiver.WeaklyConnectedComponent V)] {d : ℕ}
    (eG : G ≃* Multiplicative (Fin d → ℤ)) :
    Module.finrank ℝ (invRangeQuotient G (graphCoboundary V)) ≤
      d * Nat.card (Quiver.WeaklyConnectedComponent V) := by
  have hle := finrank_invRangeQuotient_le (graphCoboundary_smul V) (zdGenerators eG)
    (closure_range_zdGenerators eG)
  rwa [finrank_ker_graphCoboundary V, Nat.mul_comm] at hle

/-- Equality `dim_ℝ (π(U)^G / π(U^G)) = d * m` for `G ≃* Multiplicative (Fin d → ℤ)` holds iff `G`
acts freely on `V` and preserves every weakly connected component of `V`. -/
theorem prop_graph [Finite (Quiver.WeaklyConnectedComponent V)] {d : ℕ}
    (eG : G ≃* Multiplicative (Fin d → ℤ)) :
    Module.finrank ℝ (invRangeQuotient G (graphCoboundary V)) =
        d * Nat.card (Quiver.WeaklyConnectedComponent V) ↔
      (∀ (g : G) (v : V), g • v = v → g = 1) ∧
        (∀ (v : V) (g : G),
          Quiver.WeaklyConnectedComponent.mk (g • v) = Quiver.WeaklyConnectedComponent.mk v) := by
  let m := Nat.card (Quiver.WeaklyConnectedComponent V)
  let eComp : Fin m ≃ Quiver.WeaklyConnectedComponent V := (Finite.equivFinOfCardEq rfl).symm
  let b := kerGraphCoboundaryBasis eComp
  have hiff := finrank_invRangeQuotient_eq_iff_exists_delta b (zdGenerators eG)
    (closure_range_zdGenerators eG) (graphCoboundary_smul V)
  rw [show d * m = m * d from Nat.mul_comm d m, hiff, ker_graphCoboundary_le_fixedSubmodule_iff]
  refine ⟨fun ⟨hcomp, f_jk, hf⟩ ↦ ⟨fun x v hxv ↦ ?_, hcomp⟩, fun ⟨hfree, hcomp⟩ ↦ ⟨hcomp, ?_⟩⟩
  · have hker : LinearMap.ker (graphCoboundary V) ≤ fixedSubmodule G (GraphZeroForm V) :=
      ker_graphCoboundary_le_fixedSubmodule_iff.mpr hcomp
    let k : Fin m := eComp.symm (Quiver.WeaklyConnectedComponent.mk v)
    have hbk_v : (b k : GraphZeroForm V) v = 1 := by
      rw [coe_kerGraphCoboundaryBasis, componentIndicator_apply_eq (eComp.apply_symm_apply _).symm]
    apply eG.injective; apply Multiplicative.toAdd.injective
    rw [map_one, toAdd_one]; ext j
    have hf_pre : f_jk j k ∈ preimageInv G (graphCoboundary V) := by
      rw [mem_preimageInv_iff,
        mem_fixedSubmodule_iff_of_closure_eq_top (closure_range_zdGenerators eG)]
      intro i; rw [← sub_eq_zero, ← graphCoboundary_smul V, ← map_sub, hf i j k]
      split_ifs; exacts [(b k).2, map_zero _]
    exact coord_eq_zero_of_smul_fix hker (zdGenerators eG) (Multiplicative.toAdd (eG x)) hxv
      hf_pre (by rw [zdGenerators_prod_zpow eG x]) j (fun i ↦ hf i j k) hbk_v
  · refine ⟨zdGraphCocycleLifts eG eComp, fun i j k ↦ ?_⟩
    rw [coe_kerGraphCoboundaryBasis]
    exact zdGraphCocycleLifts_smul_sub eG eComp hfree hcomp i j k

/-- Closed `1`-cochain decomposition for free component-preserving actions of `G ≅ ℤ^d`. -/
theorem closed_graphOneForm_decomp {d m : ℕ}
    (eG : G ≃* Multiplicative (Fin d → ℤ))
    (eComp : Fin m ≃ Quiver.WeaklyConnectedComponent V)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hcomp : ∀ (v : V) (g : G),
      Quiver.WeaklyConnectedComponent.mk (g • v) = Quiver.WeaklyConnectedComponent.mk v)
    {w : GraphOneForm V} (hw_closed : IsClosedGraphOneForm w)
    (hw_fixed : w ∈ fixedSubmodule G (GraphOneForm V)) :
    ∃! a : Fin d → Fin m → ℝ,
      ∃ f ∈ fixedSubmodule G (GraphZeroForm V),
        w = graphCoboundary V
          (∑ i : Fin d, ∑ k : Fin m, a i k • zdGraphCocycleLifts eG eComp i k + f) := by
  have hw_inv : w ∈ invRange G (graphCoboundary V) :=
    mem_invRange_iff.mpr ⟨isClosedGraphOneForm_iff_mem_range.mp hw_closed, hw_fixed⟩
  have hker : LinearMap.ker (graphCoboundary V) ≤ fixedSubmodule G (GraphZeroForm V) :=
    ker_graphCoboundary_le_fixedSubmodule_iff.mpr hcomp
  let b := kerGraphCoboundaryBasis eComp
  have hu : ∀ i j k,
      zdGenerators eG i • zdGraphCocycleLifts eG eComp j k - zdGraphCocycleLifts eG eComp j k =
        if i = j then (b k : GraphZeroForm V) else 0 := by
    intro i j k; rw [coe_kerGraphCoboundaryBasis]
    exact zdGraphCocycleLifts_smul_sub eG eComp hfree hcomp i j k
  obtain ⟨a, ha_ex, ha_uniq⟩ := cor_decomp b (zdGenerators eG) (closure_range_zdGenerators eG)
    (graphCoboundary_smul V) hker (zdGraphCocycleLifts eG eComp) hu hw_inv
  exact ⟨a, ha_ex, fun a' ⟨f', hf'_fixed, hwf'⟩ ↦
    ha_uniq (zdGraphCocycleLifts eG eComp) hu a' f' hf'_fixed hwf'⟩

end FreeAbelianGraph

/-! ### General group actions on connected symmetric digraphs and sharp equality criterion -/

/-- On a connected symmetric digraph, `ker (graphCoboundary V)` is contained in
`fixedSubmodule G (GraphZeroForm V)`. -/
theorem ker_graphCoboundary_le_fixedSubmodule_of_connected {G V : Type*} [Group G] [Quiver V]
    [Quiver.HasInvolutiveReverse V] [MulAction G V]
    [Subsingleton (Quiver.WeaklyConnectedComponent V)] :
    LinearMap.ker (graphCoboundary V) ≤ fixedSubmodule G (GraphZeroForm V) :=
  ker_graphCoboundary_le_fixedSubmodule_iff.mpr fun _ _ ↦ Subsingleton.elim _ _

/-- Single-element basis `{constOneGraphZeroForm V}` of `ker (graphCoboundary V)` on a nonempty
connected symmetric digraph. -/
noncomputable def connectedKerBasis (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V]
    [Nonempty V] [Subsingleton (Quiver.WeaklyConnectedComponent V)] :
    Module.Basis (Fin 1) ℝ (LinearMap.ker (graphCoboundary V)) :=
  kerGraphCoboundaryBasis
    { toFun := fun _ ↦ Quiver.WeaklyConnectedComponent.mk (Classical.arbitrary V)
      invFun := fun _ ↦ 0
      left_inv := fun k ↦ Subsingleton.elim 0 k
      right_inv := fun c ↦ Subsingleton.elim _ c }

@[simp]
theorem coe_connectedKerBasis (V : Type*) [Quiver V] [Quiver.HasInvolutiveReverse V]
    [Nonempty V] [Subsingleton (Quiver.WeaklyConnectedComponent V)] (k : Fin 1) :
    (connectedKerBasis V k : GraphZeroForm V) = constOneGraphZeroForm V := by
  ext v
  simp only [connectedKerBasis, coe_kerGraphCoboundaryBasis, constOneGraphZeroForm_apply]
  exact componentIndicator_apply_eq (Subsingleton.elim _ _)

private theorem exists_zpow_prod_of_closure_eq_top {A : Type*} [CommGroup A] {d : ℕ}
    {a : Fin d → A} (ha : Subgroup.closure (Set.range a) = ⊤) (x : A) :
    ∃ c : Fin d → ℤ, x = ∏ i : Fin d, a i ^ c i := by
  let S : Subgroup A :=
    { carrier := {y : A | ∃ c : Fin d → ℤ, y = ∏ i : Fin d, a i ^ c i}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun {y₁ y₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
        ⟨c₁ + c₂, by rw [hc₁, hc₂, ← Finset.prod_mul_distrib]; simp [zpow_add]⟩
      inv_mem' := fun {y} ⟨c, hc⟩ ↦ ⟨-c, by rw [hc, ← Finset.prod_inv_distrib]; simp⟩ }
  have htop : (⊤ : Subgroup A) ≤ S := by
    rw [← ha, Subgroup.closure_le]; rintro _ ⟨i₀, rfl⟩
    refine ⟨Pi.single i₀ 1, ?_⟩
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  exact htop (Subgroup.mem_top x)

section ConnectedGeneralGroup

variable {G V : Type*} [Group G] [Quiver V] [Quiver.HasInvolutiveReverse V]
  [MulAction G V] [MulAction G (Quiver.Total V)] [IsSymmDigraphAction G V]

/-- Finite-dimensionality of `invRangeQuotient G (graphCoboundary V)` on a connected symmetric
digraph when `Abelianization G` is finitely generated. -/
theorem finiteDimensional_graph_invRangeQuotient_of_connected
    [Subsingleton (Quiver.WeaklyConnectedComponent V)] [Group.FG (Group.Abelianization G)] :
    FiniteDimensional ℝ (invRangeQuotient G (graphCoboundary V)) :=
  finiteDimensional_invRangeQuotient_of_fg_abelianization (graphCoboundary_smul V)
    ker_graphCoboundary_le_fixedSubmodule_of_connected

/-- Upper bound `dim_ℝ (π(U)^G / π(U^G)) ≤ finrank_ℤ G^ab` on a nonempty connected symmetric
digraph for `[Group.FG (Group.Abelianization G)]`. -/
theorem finrank_graph_invRangeQuotient_le_of_connected [Nonempty V]
    [Subsingleton (Quiver.WeaklyConnectedComponent V)] [Group.FG (Group.Abelianization G)] :
    Module.finrank ℝ (invRangeQuotient G (graphCoboundary V)) ≤
      Module.finrank ℤ (Additive (Group.Abelianization G)) := by
  have hle := finrank_invRangeQuotient_le_of_fg_abelianization (graphCoboundary_smul V)
    (ker_graphCoboundary_le_fixedSubmodule_of_connected (G := G) (V := V))
  have hcard : Nat.card (Quiver.WeaklyConnectedComponent V) = 1 := by
    have _ : Unique (Quiver.WeaklyConnectedComponent V) :=
      ⟨⟨Quiver.WeaklyConnectedComponent.mk (Classical.arbitrary V)⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
    exact Nat.card_unique
  rwa [finrank_ker_graphCoboundary V, hcard, Nat.one_mul] at hle

/-- Equivalence on a nonempty connected symmetric digraph between `dim_ℝ (π(U)^G / π(U^G)) = d` and
existence of Kronecker-delta lifts `f : Fin d → GraphZeroForm V` in `preimageInv`. -/
theorem finrank_graph_invRangeQuotient_eq_iff_exists_delta_of_connected [Nonempty V]
    [Subsingleton (Quiver.WeaklyConnectedComponent V)] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) = ⊤) :
    Module.finrank ℝ (invRangeQuotient G (graphCoboundary V)) = d ↔
      ∃ f : Fin d → GraphZeroForm V,
        (∀ j, f j ∈ preimageInv G (graphCoboundary V)) ∧
        ∀ i j, g i • f j - f j = if i = j then constOneGraphZeroForm V else 0 := by
  have hiff := finrank_invRangeQuotient_eq_iff_exists_delta_preimageInv (graphCoboundary_smul V)
    (ker_graphCoboundary_le_fixedSubmodule_of_connected (G := G) (V := V)) (connectedKerBasis V)
    g hg
  rw [Nat.one_mul] at hiff
  rw [hiff]
  refine ⟨fun ⟨u_jk, hu_mem, hu⟩ ↦ ⟨fun j ↦ u_jk j 0, fun j ↦ hu_mem j 0, fun i j ↦ ?_⟩,
    fun ⟨f, hf_mem, hf⟩ ↦ ⟨fun j _ ↦ f j, fun j _ ↦ hf_mem j, fun i j k ↦ ?_⟩⟩
  · have h := hu i j 0; rwa [coe_connectedKerBasis] at h
  · rw [coe_connectedKerBasis, hf i j]

/-- Sharp necessary and sufficient condition on a nonempty connected symmetric digraph for
`dim_ℝ (π(U)^G / π(U^G)) = finrank_ℤ G^ab`: equality holds iff every vertex-fixing element of `G`
maps to a finite-order element of `Abelianization G`. -/
theorem finrank_graph_invRangeQuotient_eq_iff_of_connected [Nonempty V]
    [Subsingleton (Quiver.WeaklyConnectedComponent V)] [Group.FG (Group.Abelianization G)] :
    Module.finrank ℝ (invRangeQuotient G (graphCoboundary V)) =
        Module.finrank ℤ (Additive (Group.Abelianization G)) ↔
      ∀ (g : G) (v : V), g • v = v → IsOfFinOrder (Group.Abelianization.of g) := by
  let d := Module.finrank ℤ (Additive (Group.Abelianization G))
  have hker : LinearMap.ker (graphCoboundary V) ≤ fixedSubmodule G (GraphZeroForm V) :=
    ker_graphCoboundary_le_fixedSubmodule_of_connected
  refine ⟨fun heq h v hhv ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨g, hg_gen, -⟩ := exists_generators_abelianizationFreePart G
    obtain ⟨f, hf_mem, hf_delta⟩ :=
      (finrank_graph_invRangeQuotient_eq_iff_exists_delta_of_connected g hg_gen).mp heq
    obtain ⟨c, hc⟩ := exists_zpow_prod_of_closure_eq_top hg_gen (toAbelianizationFreePart G h)
    let p : G := ((List.finRange d).map fun i ↦ g i ^ c i).prod
    have hp_free : toAbelianizationFreePart G h = toAbelianizationFreePart G p := by
      rw [hc, map_list_prod, List.map_map, ← Fin.prod_univ_def]; simp
    have hc_zero : c = 0 := funext fun j ↦
      coord_eq_zero_of_smul_fix hker g c hhv (hf_mem j)
        (smul_eq_of_toAbelianizationFreePart_eq (graphCoboundary_smul V) hker hp_free (hf_mem j))
        j (fun i ↦ hf_delta i j) rfl
    rw [hc_zero] at hc
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one] at hc
    exact toAbelianizationFreePart_eq_one_iff.mp hc
  · let eFree := abelianizationFreePartMulEquiv G
    let φ : G →* Multiplicative (Fin d → ℤ) := eFree.toMonoidHom.comp (toAbelianizationFreePart G)
    choose g hg using fun i : Fin d ↦
      toAbelianizationFreePart_surjective G (zdGenerators eFree i)
    have hg_gen : Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) = ⊤ := by
      rw [show toAbelianizationFreePart G ∘ g = zdGenerators eFree from funext hg]
      exact closure_range_zdGenerators eFree
    have hstab : ∀ (h : G) (u : V), h • u = u → φ h = 1 := fun h u hhu ↦ by
      simp [φ, toAbelianizationFreePart_eq_one_iff.mpr (hfin h u hhu)]
    let f : Fin d → GraphZeroForm V := fun j ↦ ⟨orbitLift φ j⟩
    have hf_diff : ∀ (x : G) (j : Fin d),
        x • f j - f j = (Multiplicative.toAdd (φ x) j : ℝ) • constOneGraphZeroForm V := by
      intro x j; ext v; simpa [f] using orbitLift_inv_smul_sub φ hstab x j v
    refine (finrank_graph_invRangeQuotient_eq_iff_exists_delta_of_connected g hg_gen).mpr
      ⟨f, fun j ↦ ?_, fun i j ↦ ?_⟩
    · rw [mem_preimageInv_iff, mem_fixedSubmodule_iff]; intro x
      rw [← sub_eq_zero, ← graphCoboundary_smul V, ← map_sub, hf_diff x j, map_smul]
      have hker1 : graphCoboundary V (constOneGraphZeroForm V) = 0 := by ext e; simp
      rw [hker1, smul_zero]
    · rw [hf_diff (g i) j]
      have hgi : Multiplicative.toAdd (φ (g i)) j = if i = j then 1 else 0 := by
        simp only [φ, MonoidHom.coe_comp, Function.comp_apply, hg i, MulEquiv.coe_toMonoidHom,
          zdGenerators, MulEquiv.apply_symm_apply, toAdd_ofAdd, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      rw [hgi]; split_ifs <;> simp

/-- Sufficiency: if `G` (`[Group.FG (Abelianization G)]`) acts freely on a nonempty connected
symmetric digraph `V`, then `dim_ℝ (π(U)^G / π(U^G)) = finrank_ℤ G^ab`. -/
theorem finrank_graph_invRangeQuotient_eq_of_connected_of_free [Nonempty V]
    [Subsingleton (Quiver.WeaklyConnectedComponent V)] [Group.FG (Group.Abelianization G)]
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) :
    Module.finrank ℝ (invRangeQuotient G (graphCoboundary V)) =
      Module.finrank ℤ (Additive (Group.Abelianization G)) :=
  finrank_graph_invRangeQuotient_eq_iff_of_connected.mpr fun g v hgv ↦ by
    rw [hfree g v hgv, map_one]; exact IsOfFinOrder.one

/-- Existence of Kronecker-delta `0`-cochain lifts `g i • f j - f j = δ_{i,j} 1_V` in `preimageInv`
on a nonempty connected symmetric digraph with a free `G`-action. -/
theorem exists_delta_zeroForms_of_connected_of_free [Nonempty V]
    [Subsingleton (Quiver.WeaklyConnectedComponent V)] [Group.FG (Group.Abelianization G)]
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (g : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → G)
    (hg : Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) = ⊤) :
    ∃ f : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → GraphZeroForm V,
      (∀ j, f j ∈ preimageInv G (graphCoboundary V)) ∧
      ∀ i j, g i • f j - f j = if i = j then constOneGraphZeroForm V else 0 :=
  (finrank_graph_invRangeQuotient_eq_iff_exists_delta_of_connected g hg).mp
    (finrank_graph_invRangeQuotient_eq_of_connected_of_free hfree)

end ConnectedGeneralGroup

/-! ### Counterexample to the `⇒` direction for general groups and `m = 2, d = 2` benchmark -/

section CounterexampleAndBenchmark

private theorem total_ext_of_isThin {V : Type*} [Quiver V] [Quiver.IsThin V]
    {e₁ e₂ : Quiver.Total V} (hl : e₁.left = e₂.left) (hr : e₁.right = e₂.right) :
    e₁ = e₂ := by
  rcases e₁ with ⟨l₁, r₁, h₁⟩; rcases e₂ with ⟨l₂, r₂, h₂⟩
  dsimp at hl hr; subst hl hr; congr; exact Subsingleton.elim h₁ h₂

private theorem wcc_mk_int_step {V : Type*} [Quiver V] [Quiver.HasReverse V] (f : ℤ → V)
    (hstep : ∀ n : ℤ, Nonempty (f n ⟶ f (n + 1))) (n : ℤ) :
    Quiver.WeaklyConnectedComponent.mk (f n) = Quiver.WeaklyConnectedComponent.mk (f 0) := by
  have hnat : ∀ k : ℕ,
      Quiver.WeaklyConnectedComponent.mk (f (k : ℤ)) = Quiver.WeaklyConnectedComponent.mk (f 0) :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
          obtain ⟨e⟩ := hstep (k : ℤ)
          have heq := (weaklyConnectedComponent_mk_eq_iff_nonempty_path.mpr ⟨e.toPath⟩).symm
          push_cast; exact heq.trans ih
  have hneg : ∀ k : ℕ,
      Quiver.WeaklyConnectedComponent.mk (f (-(k : ℤ))) =
        Quiver.WeaklyConnectedComponent.mk (f 0) :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
          obtain ⟨e⟩ := hstep (-((k + 1 : ℕ) : ℤ))
          have hidx : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; omega
          have heq := weaklyConnectedComponent_mk_eq_iff_nonempty_path.mpr ⟨e.toPath⟩
          rw [hidx] at heq; exact heq.trans ih
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hnat k
  · exact hneg k

/-- Vertex type of the infinite connected integer line digraph (`ℤ` with nearest-neighbor edges). -/
@[ext]
structure IntLineVertex where
  /-- Integer coordinate of a vertex on the line graph. -/
  val : ℤ
  deriving DecidableEq

/-- Inhabited instance on `IntLineVertex` at origin `0`. -/
instance instInhabitedIntLineVertex : Inhabited IntLineVertex := ⟨⟨0⟩⟩
/-- Symmetric quiver structure on `IntLineVertex` with directed edges between `n` and `n ± 1`. -/
instance instQuiverIntLineVertex : Quiver IntLineVertex where
  Hom u v := PLift (v.val = u.val + 1 ∨ v.val = u.val - 1)
/-- `IntLineVertex` is a thin quiver. -/
instance instIsThinIntLineVertex : Quiver.IsThin IntLineVertex := fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
/-- Involutive arrow reversal on `IntLineVertex` swapping `n → n + 1` and `n + 1 → n`. -/
instance instHasInvolutiveReverseIntLineVertex : Quiver.HasInvolutiveReverse IntLineVertex where
  reverse' := fun ⟨_⟩ ↦ ⟨by omega⟩
  inv' := fun ⟨_⟩ ↦ rfl
/-- `IntLineVertex` has a single weakly connected component. -/
instance instSubsingletonWCCIntLineVertex :
    Subsingleton (Quiver.WeaklyConnectedComponent IntLineVertex) where
  allEq a b := Quotient.inductionOn₂ a b fun u v ↦ by
    have h := wcc_mk_int_step (fun n : ℤ ↦ (⟨n⟩ : IntLineVertex))
      (fun _ ↦ ⟨PLift.up (Or.inl rfl)⟩)
    exact (h u.val).trans (h v.val).symm

/-- Finitely generated abelian group `ℤ × (ℤ / 2ℤ)` of free abelianization rank `1`. -/
@[ext]
structure IntZModTwo where
  /-- Infinite cyclic translation component in `Multiplicative ℤ`. -/
  shift : Multiplicative ℤ
  /-- Order-`2` torsion component in `Multiplicative (ZMod 2)`. -/
  parity : Multiplicative (ZMod 2)
  deriving DecidableEq
/-- Componentwise multiplication on `IntZModTwo`. -/
instance instMulIntZModTwo : Mul IntZModTwo :=
  ⟨fun a b ↦ ⟨a.shift * b.shift, a.parity * b.parity⟩⟩
/-- Identity element `(1, 1)` of `IntZModTwo`. -/
instance instOneIntZModTwo : One IntZModTwo := ⟨⟨1, 1⟩⟩
/-- Componentwise inverse on `IntZModTwo`. -/
instance instInvIntZModTwo : Inv IntZModTwo := ⟨fun a ↦ ⟨a.shift⁻¹, a.parity⁻¹⟩⟩
@[simp]
private theorem IntZModTwo.mul_shift (a b : IntZModTwo) : (a * b).shift = a.shift * b.shift := rfl
@[simp]
private theorem IntZModTwo.mul_parity (a b : IntZModTwo) :
    (a * b).parity = a.parity * b.parity := rfl
@[simp] private theorem IntZModTwo.one_shift : (1 : IntZModTwo).shift = 1 := rfl
@[simp] private theorem IntZModTwo.one_parity : (1 : IntZModTwo).parity = 1 := rfl
@[simp] private theorem IntZModTwo.inv_shift (a : IntZModTwo) : a⁻¹.shift = a.shift⁻¹ := rfl
@[simp] private theorem IntZModTwo.inv_parity (a : IntZModTwo) : a⁻¹.parity = a.parity⁻¹ := rfl
/-- Commutative group structure on `IntZModTwo`. -/
instance instCommGroupIntZModTwo : CommGroup IntZModTwo where
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp
  mul_comm a b := by ext <;> simp [mul_comm]

private def intZModTwoEquivProd :
    IntZModTwo ≃* Multiplicative ℤ × Multiplicative (ZMod 2) where
  toFun g := (g.shift, g.parity); invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl
  map_mul' _ _ := rfl
/-- `IntZModTwo` is finitely generated (`Group.FG`). -/
instance instGroupFGIntZModTwo : Group.FG IntZModTwo := by
  have _ : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  have _ : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp ‹_›
  exact Group.fg_of_surjective (f := intZModTwoEquivProd.symm.toMonoidHom)
    intZModTwoEquivProd.symm.surjective

/-- The free rank `finrank ℤ (Additive (Abelianization IntZModTwo))` equals `1`. -/
theorem finrank_abelianization_intZModTwo :
    Module.finrank ℤ (Additive (Group.Abelianization IntZModTwo)) = 1 := by
  let toPair : IntZModTwo →* Multiplicative (ℤ × ZMod 2) :=
    { toFun := fun g ↦
        Multiplicative.ofAdd (Multiplicative.toAdd g.shift, Multiplicative.toAdd g.parity)
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [← ofAdd_add]; simp }
  let fromPair : Multiplicative (ℤ × ZMod 2) →* IntZModTwo :=
    { toFun := fun p ↦
        ⟨Multiplicative.ofAdd (Multiplicative.toAdd p).1,
         Multiplicative.ofAdd (Multiplicative.toAdd p).2⟩
      map_one' := by ext <;> simp
      map_mul' := fun a b ↦ by ext <;> simp [ofAdd_add] }
  let eMul : Group.Abelianization IntZModTwo ≃* Multiplicative (ℤ × ZMod 2) :=
    { toFun := Group.Abelianization.lift toPair, invFun := Group.Abelianization.of.comp fromPair
      left_inv := fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_mul' := map_mul _ }
  let eLin : Additive (Group.Abelianization IntZModTwo) ≃ₗ[ℤ] ℤ × ZMod 2 :=
    ((MulEquiv.toAdditive eMul).trans
      (AddEquiv.additiveMultiplicative (ℤ × ZMod 2))).toIntLinearEquiv
  let fstMap : ℤ × ZMod 2 →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ (ZMod 2)
  have hfst_surj : Function.Surjective fstMap := fun n ↦ ⟨(n, 0), rfl⟩
  have hker_tor : LinearMap.ker fstMap ≤ Submodule.torsion ℤ (ℤ × ZMod 2) := fun p hp ↦ by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨(2 : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)⟩, ?_⟩
    have hp1 : p.1 = 0 := hp
    ext
    · change (2 : ℤ) * p.1 = 0; rw [hp1, mul_zero]
    · change (2 : ℤ) • p.2 = 0; rw [zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
  rw [eLin.finrank_eq, ← finrank_quotient_eq_of_le_torsion hker_tor,
    (fstMap.quotKerEquivOfSurjective hfst_surj).finrank_eq, Module.finrank_self]

/-- Action of `IntZModTwo` on `IntLineVertex` by integer shifts `(n, ε) • x = x + n`. -/
instance instMulActionIntZModTwoVertex : MulAction IntZModTwo IntLineVertex where
  smul g v := ⟨v.val + Multiplicative.toAdd g.shift⟩
  one_smul v := by ext; change v.val + Multiplicative.toAdd (1 : Multiplicative ℤ) = v.val; simp
  mul_smul g₁ g₂ v := by
    ext
    change v.val + Multiplicative.toAdd (g₁.shift * g₂.shift) =
      v.val + Multiplicative.toAdd g₂.shift + Multiplicative.toAdd g₁.shift
    rw [toAdd_mul]; omega
/-- Induced action of `IntZModTwo` on `Quiver.Total IntLineVertex`. -/
instance instMulActionIntZModTwoTotal : MulAction IntZModTwo (Quiver.Total IntLineVertex) where
  smul g e := ⟨g • e.left, g • e.right, ⟨by
    rcases e.hom with ⟨h | h⟩
    · left; change e.right.val + _ = (e.left.val + _) + 1; omega
    · right; change e.right.val + _ = (e.left.val + _) - 1; omega⟩⟩
  one_smul e := by exact total_ext_of_isThin (one_smul _ e.left) (one_smul _ e.right)
  mul_smul g₁ g₂ e := by exact total_ext_of_isThin (mul_smul g₁ g₂ e.left) (mul_smul g₁ g₂ e.right)
/-- `IntZModTwo` acts on `IntLineVertex` by symmetric digraph automorphisms. -/
instance instIsSymmDigraphActionIntZModTwo :
    IsSymmDigraphAction IntZModTwo IntLineVertex where
  smul_left _ _ := rfl; smul_right _ _ := rfl
  smul_reverseTotal _ _ := by exact total_ext_of_isThin rfl rfl

/-- Counterexample showing that on a nonempty connected symmetric digraph (`IntLineVertex`), a
finitely generated group (`IntZModTwo`) can satisfy
`dim_ℝ (π(U)^G / π(U^G)) = finrank_ℤ G^ab` (`= 1`) without acting freely on vertices. -/
theorem counterexample_connected_graph_eq_not_free :
    Nonempty IntLineVertex ∧
    Subsingleton (Quiver.WeaklyConnectedComponent IntLineVertex) ∧
    Module.finrank ℤ (Additive (Group.Abelianization IntZModTwo)) = 1 ∧
    Module.finrank ℝ (invRangeQuotient IntZModTwo (graphCoboundary IntLineVertex)) =
      Module.finrank ℤ (Additive (Group.Abelianization IntZModTwo)) ∧
    ¬ (∀ (g : IntZModTwo) (v : IntLineVertex), g • v = v → g = 1) := by
  refine ⟨inferInstance, inferInstance, finrank_abelianization_intZModTwo, ?_, ?_⟩
  · refine finrank_graph_invRangeQuotient_eq_iff_of_connected.mpr fun g v hgv ↦ ?_
    have hshift : Multiplicative.toAdd g.shift = 0 := by
      have hval := congrArg IntLineVertex.val hgv
      change v.val + Multiplicative.toAdd g.shift = v.val at hval; omega
    let parInl : Multiplicative (ZMod 2) →* IntZModTwo :=
      { toFun := fun ε ↦ ⟨1, ε⟩
        map_one' := by ext <;> simp
        map_mul' := fun _ _ ↦ by ext <;> simp }
    have hg_eq : g = parInl g.parity := by
      ext
      · exact Multiplicative.toAdd.injective hshift
      · rfl
    rw [hg_eq]
    exact (Group.Abelianization.of.comp parInl).isOfFinOrder (isOfFinOrder_of_finite g.parity)
  · intro hfree
    let g₀ : IntZModTwo := ⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩
    have hfix : g₀ • (⟨0⟩ : IntLineVertex) = ⟨0⟩ := by ext; rfl
    have hg₀_eq :=
      congrArg (fun x : IntZModTwo ↦ Multiplicative.toAdd x.parity) (hfree g₀ ⟨0⟩ hfix)
    exact one_ne_zero hg₀_eq

/-- Vertex type of a two-component 2D square lattice symmetric digraph (`m = 2`, `d = 2`). -/
@[ext]
structure TwoCompLatticeVertex where
  /-- Connected-component index in `Fin 2`. -/
  comp : Fin 2
  /-- First integer lattice coordinate. -/
  x : ℤ
  /-- Second integer lattice coordinate. -/
  y : ℤ
  deriving DecidableEq
/-- Symmetric quiver structure on `TwoCompLatticeVertex` with nearest-neighbor 2D grid edges. -/
instance instQuiverTwoCompLatticeVertex : Quiver TwoCompLatticeVertex where
  Hom u v := PLift (u.comp = v.comp ∧
    ((v.x = u.x + 1 ∧ v.y = u.y) ∨ (v.x = u.x - 1 ∧ v.y = u.y) ∨
     (v.x = u.x ∧ v.y = u.y + 1) ∨ (v.x = u.x ∧ v.y = u.y - 1)))
/-- `TwoCompLatticeVertex` is a thin quiver. -/
instance instIsThinTwoCompLatticeVertex : Quiver.IsThin TwoCompLatticeVertex :=
  fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
/-- Involutive arrow reversal on `TwoCompLatticeVertex`. -/
instance instHasInvolutiveReverseTwoCompLatticeVertex :
    Quiver.HasInvolutiveReverse TwoCompLatticeVertex where
  reverse' := fun ⟨⟨hc, _⟩⟩ ↦ ⟨⟨hc.symm, by omega⟩⟩
  inv' := fun ⟨_⟩ ↦ rfl

private theorem twoCompLattice_mk_eq_iff (u v : TwoCompLatticeVertex) :
    Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v ↔
      u.comp = v.comp := by
  refine ⟨fun heq ↦ ?_, fun hcomp ↦ ?_⟩
  · obtain ⟨p⟩ := weaklyConnectedComponent_mk_eq_iff_nonempty_path.mp heq; clear heq
    induction p with
    | nil => rfl
    | cons _ e ih => exact ih.trans e.down.1
  · have hx := fun (c : Fin 2) (y : ℤ) ↦
      wcc_mk_int_step (fun x : ℤ ↦ (⟨c, x, y⟩ : TwoCompLatticeVertex))
        (fun _ ↦ ⟨PLift.up ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)
    have hy := fun (c : Fin 2) ↦
      wcc_mk_int_step (fun y : ℤ ↦ (⟨c, 0, y⟩ : TwoCompLatticeVertex))
        (fun _ ↦ ⟨PLift.up ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩)
    calc Quiver.WeaklyConnectedComponent.mk u
        = Quiver.WeaklyConnectedComponent.mk ⟨u.comp, 0, u.y⟩ := hx u.comp u.y u.x
      _ = Quiver.WeaklyConnectedComponent.mk ⟨u.comp, 0, 0⟩ := hy u.comp u.y
      _ = Quiver.WeaklyConnectedComponent.mk ⟨v.comp, 0, 0⟩ := by rw [hcomp]
      _ = Quiver.WeaklyConnectedComponent.mk ⟨v.comp, 0, v.y⟩ := (hy v.comp v.y).symm
      _ = Quiver.WeaklyConnectedComponent.mk v := (hx v.comp v.y v.x).symm

/-- Equivalence between `Quiver.WeaklyConnectedComponent TwoCompLatticeVertex` and `Fin 2`. -/
def twoCompLatticeWCCEquiv : Quiver.WeaklyConnectedComponent TwoCompLatticeVertex ≃ Fin 2 where
  toFun := Quotient.lift (fun u ↦ u.comp) fun u v huv ↦
    (twoCompLattice_mk_eq_iff u v).mp (Quotient.sound huv)
  invFun c := Quiver.WeaklyConnectedComponent.mk ⟨c, 0, 0⟩
  left_inv q := Quotient.inductionOn q fun u ↦ (twoCompLattice_mk_eq_iff ⟨u.comp, 0, 0⟩ u).mpr rfl
  right_inv _ := by rfl
/-- `TwoCompLatticeVertex` has finitely many weakly connected components (`2`). -/
instance instFiniteWCCTwoCompLatticeVertex :
    Finite (Quiver.WeaklyConnectedComponent TwoCompLatticeVertex) :=
  Finite.of_equiv (Fin 2) twoCompLatticeWCCEquiv.symm
/-- Component-preserving `ℤ²` translation action on `TwoCompLatticeVertex`. -/
instance instMulActionZdTwoCompLatticeVertex :
    MulAction (Multiplicative (Fin 2 → ℤ)) TwoCompLatticeVertex where
  smul g v := ⟨v.comp, v.x + Multiplicative.toAdd g 0, v.y + Multiplicative.toAdd g 1⟩
  one_smul v := by
    ext
    · rfl
    · change v.x + Multiplicative.toAdd (1 : Multiplicative (Fin 2 → ℤ)) 0 = v.x; simp
    · change v.y + Multiplicative.toAdd (1 : Multiplicative (Fin 2 → ℤ)) 1 = v.y; simp
  mul_smul g₁ g₂ v := by
    ext
    · rfl
    · change v.x + Multiplicative.toAdd (g₁ * g₂) 0 =
        v.x + Multiplicative.toAdd g₂ 0 + Multiplicative.toAdd g₁ 0; rw [toAdd_mul]; simp; omega
    · change v.y + Multiplicative.toAdd (g₁ * g₂) 1 =
        v.y + Multiplicative.toAdd g₂ 1 + Multiplicative.toAdd g₁ 1; rw [toAdd_mul]; simp; omega
/-- Induced `ℤ²` action on `Quiver.Total TwoCompLatticeVertex`. -/
instance instMulActionZdTwoCompLatticeTotal :
    MulAction (Multiplicative (Fin 2 → ℤ)) (Quiver.Total TwoCompLatticeVertex) where
  smul g e := ⟨g • e.left, g • e.right, ⟨by
    rcases e.hom with ⟨⟨hc, _⟩⟩; refine ⟨hc, ?_⟩
    change (e.right.x + _ = (e.left.x + _) + 1 ∧ e.right.y + _ = e.left.y + _) ∨
      (e.right.x + _ = (e.left.x + _) - 1 ∧ e.right.y + _ = e.left.y + _) ∨
      (e.right.x + _ = e.left.x + _ ∧ e.right.y + _ = (e.left.y + _) + 1) ∨
      (e.right.x + _ = e.left.x + _ ∧ e.right.y + _ = (e.left.y + _) - 1); omega⟩⟩
  one_smul e := by exact total_ext_of_isThin (one_smul _ e.left) (one_smul _ e.right)
  mul_smul g₁ g₂ e := by exact total_ext_of_isThin (mul_smul g₁ g₂ e.left) (mul_smul g₁ g₂ e.right)
/-- `Multiplicative (Fin 2 → ℤ)` acts on `TwoCompLatticeVertex` by symmetric digraph automorphisms.
-/
instance instIsSymmDigraphActionTwoCompLattice :
    IsSymmDigraphAction (Multiplicative (Fin 2 → ℤ)) TwoCompLatticeVertex where
  smul_left _ _ := rfl; smul_right _ _ := rfl
  smul_reverseTotal _ _ := by exact total_ext_of_isThin rfl rfl

/-- Non-vacuity benchmark for `prop_graph` with `d = 2` and `m = 2`, achieving dimension `4`. -/
theorem benchmark_prop_graph_two_components :
    Nat.card (Quiver.WeaklyConnectedComponent TwoCompLatticeVertex) = 2 ∧
    Module.finrank ℝ (invRangeQuotient (Multiplicative (Fin 2 → ℤ))
      (graphCoboundary TwoCompLatticeVertex)) = 4 := by
  have hcard : Nat.card (Quiver.WeaklyConnectedComponent TwoCompLatticeVertex) = 2 := by
    rw [Nat.card_congr twoCompLatticeWCCEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  have heq :=
    (prop_graph (V := TwoCompLatticeVertex) (MulEquiv.refl (Multiplicative (Fin 2 → ℤ)))).mpr
  rw [hcard] at heq
  refine heq ⟨fun g v hgv ↦ ?_, fun v g ↦ (twoCompLattice_mk_eq_iff (g • v) v).mpr rfl⟩
  apply Multiplicative.toAdd.injective; rw [toAdd_one]; ext i; fin_cases i
  · have hx := congrArg TwoCompLatticeVertex.x hgv
    change v.x + Multiplicative.toAdd g 0 = v.x at hx; change Multiplicative.toAdd g 0 = 0; omega
  · have hy := congrArg TwoCompLatticeVertex.y hgv
    change v.y + Multiplicative.toAdd g 1 = v.y at hy; change Multiplicative.toAdd g 1 = 0; omega
end CounterexampleAndBenchmark

/-! ### Single-site formal sums over a connected locale -/

section SiteFormalSums
/-- Space of formal single-site sums `η ↦ ∑_{x ∈ V} coeff x (η x)` over a locale `V` and state
space `S`. -/
@[ext]
structure SiteFormalSum (V S : Type*) where
  /-- Site-indexed family of single-site real observables `S → ℝ`. -/
  coeff : V → S → ℝ
/-- Additive commutative group structure on `SiteFormalSum V S`. -/
instance instAddCommGroupSiteFormalSum (V S : Type*) : AddCommGroup (SiteFormalSum V S) where
  zero := ⟨0⟩; add F₁ F₂ := ⟨F₁.coeff + F₂.coeff⟩
  neg F := ⟨-F.coeff⟩; sub F₁ F₂ := ⟨F₁.coeff - F₂.coeff⟩
  add_assoc F₁ F₂ F₃ := by ext x s; exact add_assoc (F₁.coeff x s) (F₂.coeff x s) (F₃.coeff x s)
  zero_add F := by ext x s; exact zero_add (F.coeff x s)
  add_zero F := by ext x s; exact add_zero (F.coeff x s)
  nsmul n F := ⟨n • F.coeff⟩; zsmul n F := ⟨n • F.coeff⟩
  nsmul_zero F := by ext x s; exact zero_nsmul (F.coeff x s)
  nsmul_succ n F := by ext x s; exact succ_nsmul (F.coeff x s) n
  zsmul_zero' F := by ext x s; exact zero_zsmul (F.coeff x s)
  zsmul_succ' n F := by ext x s; exact SubNegMonoid.zsmul_succ' n (F.coeff x s)
  zsmul_neg' n F := by ext x s; exact SubNegMonoid.zsmul_neg' n (F.coeff x s)
  neg_add_cancel F := by ext x s; exact neg_add_cancel (F.coeff x s)
  add_comm F₁ F₂ := by ext x s; exact add_comm (F₁.coeff x s) (F₂.coeff x s)
  sub_eq_add_neg F₁ F₂ := by ext x s; exact sub_eq_add_neg (F₁.coeff x s) (F₂.coeff x s)
/-- Real scalar multiplication on `SiteFormalSum V S`. -/
instance instSMulRealSiteFormalSum (V S : Type*) : SMul ℝ (SiteFormalSum V S) :=
  ⟨fun r F ↦ ⟨r • F.coeff⟩⟩
@[simp, grind =]
theorem SiteFormalSum.zero_coeff {V S : Type*} (x : V) (s : S) :
    (0 : SiteFormalSum V S).coeff x s = 0 := by rfl
@[simp, grind =]
theorem SiteFormalSum.add_coeff {V S : Type*} (F₁ F₂ : SiteFormalSum V S) (x : V) (s : S) :
    (F₁ + F₂).coeff x s = F₁.coeff x s + F₂.coeff x s := by rfl
@[simp, grind =]
theorem SiteFormalSum.neg_coeff {V S : Type*} (F : SiteFormalSum V S) (x : V) (s : S) :
    (-F).coeff x s = -F.coeff x s := by rfl
@[simp, grind =]
theorem SiteFormalSum.sub_coeff {V S : Type*} (F₁ F₂ : SiteFormalSum V S) (x : V) (s : S) :
    (F₁ - F₂).coeff x s = F₁.coeff x s - F₂.coeff x s := by rfl
@[simp, grind =]
theorem SiteFormalSum.smul_coeff {V S : Type*} (r : ℝ) (F : SiteFormalSum V S) (x : V) (s : S) :
    (r • F).coeff x s = r * F.coeff x s := by rfl
/-- Real vector space structure on `SiteFormalSum V S`. -/
instance instModuleRealSiteFormalSum (V S : Type*) : Module ℝ (SiteFormalSum V S) where
  one_smul F := by ext x s; exact one_mul (F.coeff x s)
  zero_smul F := by ext x s; exact zero_mul (F.coeff x s)
  mul_smul r c F := by ext x s; exact mul_assoc r c (F.coeff x s)
  smul_zero r := by ext x s; exact mul_zero r
  smul_add r F₁ F₂ := by ext x s; exact mul_add r (F₁.coeff x s) (F₂.coeff x s)
  add_smul r c F := by ext x s; exact add_mul r c (F.coeff x s)

/-- Induced left linear `G`-action on `SiteFormalSum V S` defined by
`(g • F).coeff x s = F.coeff (g⁻¹ • x) s`. -/
instance instDistribMulActionSiteFormalSum {G V S : Type*} [Group G] [MulAction G V] :
    DistribMulAction G (SiteFormalSum V S) where
  smul g F := ⟨fun x s ↦ F.coeff (g⁻¹ • x) s⟩
  one_smul F := by ext x s; change F.coeff (1⁻¹ • x) s = F.coeff x s; simp
  mul_smul g₁ g₂ F := by
    ext x s; change F.coeff ((g₁ * g₂)⁻¹ • x) s = F.coeff (g₂⁻¹ • (g₁⁻¹ • x)) s; simp [mul_smul]
  smul_zero g := by ext x s; change (0 : SiteFormalSum V S).coeff (g⁻¹ • x) s = 0; rfl
  smul_add g F₁ F₂ := by
    ext x s
    change (F₁ + F₂).coeff (g⁻¹ • x) s = F₁.coeff (g⁻¹ • x) s + F₂.coeff (g⁻¹ • x) s; rfl

@[simp, grind =]
theorem SiteFormalSum.smul_group_coeff {G V S : Type*} [Group G] [MulAction G V]
    (g : G) (F : SiteFormalSum V S) (x : V) (s : S) :
    (g • F).coeff x s = F.coeff (g⁻¹ • x) s := by rfl

/-- Commutativity of the `G`-action and `ℝ`-scalar multiplication on `SiteFormalSum V S`. -/
instance instSMulCommClassSiteFormalSum {G V S : Type*} [Group G] [MulAction G V] :
    SMulCommClass G ℝ (SiteFormalSum V S) where
  smul_comm _ _ _ := by ext _ _; rfl

/-- Single-site observable `ξ_x` supported at a single vertex `x : V`. -/
def singleSite {V S : Type*} [DecidableEq V] (x : V) (ξ : S → ℝ) : SiteFormalSum V S :=
  ⟨fun y s ↦ if y = x then ξ s else 0⟩
/-- Under the induced left `G`-action, `g • singleSite x ξ = singleSite (g • x) ξ`. -/
@[simp]
theorem smul_singleSite {G V S : Type*} [Group G] [MulAction G V] [DecidableEq V]
    (g : G) (x : V) (ξ : S → ℝ) : g • singleSite x ξ = singleSite (g • x) ξ := by
  ext y s; simp [singleSite, inv_smul_eq_iff]

/-- Evaluation of a `SiteFormalSum V S` on a configuration `η : V → S` over a finite locale `V`. -/
def evalSiteFormalSum {V S : Type*} [Fintype V] (F : SiteFormalSum V S) (η : V → S) : ℝ :=
  ∑ x : V, F.coeff x (η x)

/-- Translation-invariant unweighted site sum `ξ_X = ∑_{x ∈ V} ξ_x` associated to `ξ : S → ℝ`. -/
def siteSum (V : Type*) {S : Type*} (ξ : S → ℝ) : SiteFormalSum V S := ⟨fun _ s ↦ ξ s⟩
@[simp, grind =]
theorem siteSum_coeff (V : Type*) {S : Type*} (ξ : S → ℝ) (x : V) (s : S) :
    (siteSum V ξ).coeff x s = ξ s := by rfl

/-- Weighted single-site formal sum `f̃ = ∑_{x ∈ V} f(x) ξ_x` for `f : V → ℝ` and `ξ : S → ℝ`. -/
def weightedSiteSum {V S : Type*} (f : V → ℝ) (ξ : S → ℝ) : SiteFormalSum V S :=
  ⟨fun x s ↦ f x * ξ s⟩
@[simp, grind =]
theorem weightedSiteSum_coeff {V S : Type*} (f : V → ℝ) (ξ : S → ℝ) (x : V) (s : S) :
    (weightedSiteSum f ξ).coeff x s = f x * ξ s := by rfl

/-- Every unweighted site sum `siteSum V ξ` (`ξ_X`) is invariant under the induced action of `G`. -/
theorem siteSum_mem_fixedSubmodule {G V S : Type*} [Group G] [MulAction G V] (ξ : S → ℝ) :
    siteSum V ξ ∈ fixedSubmodule G (SiteFormalSum V S) := by
  rw [mem_fixedSubmodule_iff]; intro g; ext x s; rfl

/-- Cocycle computation under the forward-shift convention `f_j (g_i • x) - f_j x = δ_{i,j}`:
`(g_i - id) (weightedSiteSum (f j) ξ) = -δ_{i,j} (siteSum V ξ)`. -/
theorem smul_sub_weightedSiteSum_of_shift {G V S : Type*} [Group G] [MulAction G V] {d : ℕ}
    (g : Fin d → G) (f : Fin d → V → ℝ)
    (hf : ∀ (i j : Fin d) (x : V), f j (g i • x) - f j x = if i = j then 1 else 0)
    (ξ : S → ℝ) (i j : Fin d) :
    g i • weightedSiteSum (f j) ξ - weightedSiteSum (f j) ξ =
      if i = j then -siteSum V ξ else 0 := by
  ext x s; have hshift := hf i j ((g i)⁻¹ • x); rw [smul_inv_smul] at hshift
  have hdiff : f j ((g i)⁻¹ • x) - f j x = -(if i = j then (1 : ℝ) else 0) := by linarith
  change f j ((g i)⁻¹ • x) * ξ s - f j x * ξ s = (if i = j then -siteSum V ξ else 0).coeff x s
  rw [← sub_mul, hdiff]; split_ifs <;> simp

/-- Cocycle computation under the left-action convention `g_i • f_j - f_j = δ_{i,j} 1_V`:
`(g_i - id) (weightedSiteSum (f j).toFun ξ) = δ_{i,j} (siteSum V ξ)`. -/
theorem smul_sub_weightedSiteSum_of_zeroForm {G V S : Type*} [Group G] [MulAction G V] {d : ℕ}
    (g : Fin d → G) (f : Fin d → GraphZeroForm V)
    (hf : ∀ i j : Fin d, g i • f j - f j = if i = j then constOneGraphZeroForm V else 0)
    (ξ : S → ℝ) (i j : Fin d) :
    g i • weightedSiteSum (f j).toFun ξ - weightedSiteSum (f j).toFun ξ =
      if i = j then siteSum V ξ else 0 := by
  ext x s; have hval := congrArg (fun φ : GraphZeroForm V ↦ φ x) (hf i j)
  simp only [GraphZeroForm.sub_apply, GraphZeroForm.smul_group_apply] at hval
  change f j ((g i)⁻¹ • x) * ξ s - f j x * ξ s = (if i = j then siteSum V ξ else 0).coeff x s
  rw [← sub_mul, hval]; split_ifs <;> simp

/-- Connected-locale cocycle lift existence: when `G` (`[Group.FG (Abelianization G)]`) acts freely
by symmetric digraph automorphisms on a nonempty connected quiver `V`, for any generating tuple `g`
of `AbelianizationFreePart G` (`d = finrank_ℤ G^ab`), there exist `f : Fin d → V → ℝ` satisfying
`f j (g i • x) - f j x = δ_{i,j}` and
`g i • weightedSiteSum (f j) ξ - weightedSiteSum (f j) ξ = -δ_{i,j} siteSum V ξ`. -/
theorem exists_weightedSiteSum_cocycle_of_connected_free {G V : Type*} (S : Type*) [Group G]
    [Quiver V] [Quiver.HasInvolutiveReverse V] [MulAction G V] [MulAction G (Quiver.Total V)]
    [IsSymmDigraphAction G V] [Nonempty V] [Subsingleton (Quiver.WeaklyConnectedComponent V)]
    [Group.FG (Group.Abelianization G)] (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (g : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → G)
    (hg : Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) = ⊤) :
    ∃ f : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → V → ℝ,
      (∀ i j (x : V), f j (g i • x) - f j x = if i = j then 1 else 0) ∧
      ∀ (ξ : S → ℝ) i j,
        g i • weightedSiteSum (f j) ξ - weightedSiteSum (f j) ξ =
          if i = j then -siteSum V ξ else 0 := by
  obtain ⟨F, -, hF⟩ := exists_delta_zeroForms_of_connected_of_free hfree g hg
  let f : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → V → ℝ := fun j x ↦ -(F j x)
  have hf_shift : ∀ i j (x : V), f j (g i • x) - f j x = if i = j then 1 else 0 := fun i j x ↦ by
    have hval := congrArg (fun φ : GraphZeroForm V ↦ φ (g i • x)) (hF i j)
    simp only [GraphZeroForm.sub_apply, GraphZeroForm.smul_group_apply, inv_smul_smul] at hval
    dsimp only [f]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, constOneGraphZeroForm_apply] at hval ⊢; linarith
    · simp only [hij, ite_false, GraphZeroForm.zero_apply] at hval ⊢; linarith
  exact ⟨f, hf_shift, fun ξ i j ↦ smul_sub_weightedSiteSum_of_shift g f hf_shift ξ i j⟩

end SiteFormalSums

end Papers.arxiv_2312_07543
