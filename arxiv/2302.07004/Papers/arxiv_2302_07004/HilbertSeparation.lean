module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola, "On
   global solvability of a class of possibly nonconvex QCQP problems in Hilbert spaces",
   arXiv:2302.07004 (v1), https://arxiv.org/abs/2302.07004. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Subdifferentials, Proper Separation, and Adjoint Decompositions in Hilbert Spaces

This module formalizes the convex-analytic and functional-analytic preliminaries from Section 2 of
Bednarczuk and Bruccola (`arXiv:2302.07004v1`) under standard Lean axioms, building directly on
`Mathlib` and `TauCeti`.

First, for extended-real-valued functions $f : H \to ]-\infty, +\infty]$ on a real inner product
space $H$, we define properness (`IsProper`), connect `TauCeti.subdifferential` for the inner
product pairing to the real subgradient inequality and gradient singleton identity on real-valued
differentiable convex functions, and establish Fermat's global optimality characterization
$\mathrm{Arg\,min}\,f = \{x \in H \mid 0 \in \partial f(x)\}$ (`fermat_optimality`).

Second, in $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), we bridge `intrinsicInterior ℝ C` to the
closed-ball relative interior characterization, formalize hyperplane separation and proper
hyperplane separation (`SeparatesHyperplane`, `SeparatesProperly`,
`ExistsProperSeparatingHyperplane`), and prove Rockafellar's finite-dimensional proper separation
characterization via disjointness of relative interiors
(`existsProperSeparatingHyperplane_iff_disjoint_intrinsicInterior`) together with its
full-dimensional specialization (`existsProperSeparatingHyperplane_iff_disjoint_interior`).

Third, in real Hilbert spaces, we formalize finite codimension of closed subspaces (`HasCodim`),
prove Deutsch's characterization of codimension-$m$ closed subspaces as intersections of $m$
linearly independent orthogonal hyperplanes (`hasCodim_iff_eq_iInter_orthogonal`), and establish the
range-kernel orthogonality and direct-sum identities for bounded linear operators and their
adjoints.

## Main declarations

* `IsProper`, `isProper_def`, `isProper_iff`, `isProper_coe` — proper extended-real functions on a
  space $H$ and properness of coerced real-valued functions.
* `mem_subdifferential_coe_inner_iff`, `subdifferential_coe_eq_singleton_gradient` — subgradient
  inequality and singleton-gradient subdifferential identity for real-valued functions on $H$.
* `fermat_optimality`, `isMinOn_univ_iff_gradient_eq_zero` — Fermat optimality characterization for
  proper extended-real functions and its gradient corollary for differentiable convex functions.
* `mem_intrinsicInterior_iff_closedBall`, `intrinsicInterior_eq_interior_of_affineSpan_eq_top` —
  closed-ball description of relative interior in $\mathbb{R}^n$ and agreement with `interior` for
  full-dimensional sets.
* `SeparatesHyperplane`, `separatesHyperplane_def`, `separatesHyperplane_iff`,
  `SeparatesHyperplane.symm` — hyperplane separation of subsets of $\mathbb{R}^n$.
* `SeparatesProperly`, `separatesProperly_def`, `separatesProperly_iff`,
  `SeparatesProperly.symm`, `exists_separatesProperly_le_ge` — proper hyperplane separation and
  sign-normalized witness extraction.
* `ExistsProperSeparatingHyperplane`, `existsProperSeparatingHyperplane_def`,
  `existsProperSeparatingHyperplane_iff`, `ExistsProperSeparatingHyperplane.symm` — existence of a
  properly separating hyperplane in $\mathbb{R}^n$.
* `existsProperSeparatingHyperplane_iff_disjoint_intrinsicInterior`,
  `existsProperSeparatingHyperplane_iff_disjoint_interior` — necessary and sufficient disjointness
  conditions for proper separation of nonempty convex sets in $\mathbb{R}^n$.
* `HasCodim`, `hasCodim_def`, `hasCodim_iff`, `hasCodim_iff_eq_iInter_orthogonal` — finite
  codimension of closed subspaces and characterization via orthogonal hyperplanes.
* `closure_range_eq_orthogonal_ker_adjoint`, `ker_eq_orthogonal_range_adjoint`,
  `ker_adjoint_eq_orthogonal_range`, `isCompl_closure_range_ker_adjoint`,
  `isCompl_ker_closure_range_adjoint`, `isCompl_ker_range_adjoint_of_finiteDimensional` — adjoint
  range-kernel orthogonality and direct-sum decompositions in Hilbert spaces.
* `exists_ker_ne_orthogonal_range`, `exists_not_isCompl_ker_range_adjoint` — counterexamples
  documenting the two statement discrepancies in Section 2.2 of `arXiv:2302.07004v1`.

## Source correspondence

* Equation (2.1): `mem_intrinsicInterior_iff_closedBall`.
* Equation (2.2) and differentiable convex gradient remark:
  `mem_subdifferential_coe_inner_iff`, `subdifferential_coe_eq_singleton_gradient`.
* Theorem 2 (`\label{fermat}`, Fermat optimality conditions) and smooth convex specialization:
  `IsProper`, `isProper_def`, `isProper_iff`, `isProper_coe`, `fermat_optimality`,
  `isMinOn_univ_iff_gradient_eq_zero`.
* Definition 2: `SeparatesHyperplane`, `separatesHyperplane_def`,
  `separatesHyperplane_iff`, `SeparatesHyperplane.symm`, `SeparatesProperly`,
  `separatesProperly_def`, `separatesProperly_iff`, `SeparatesProperly.symm`,
  `exists_separatesProperly_le_ge`, `ExistsProperSeparatingHyperplane`,
  `existsProperSeparatingHyperplane_def`, `existsProperSeparatingHyperplane_iff`,
  `ExistsProperSeparatingHyperplane.symm`.
* Theorem 3:
  `existsProperSeparatingHyperplane_iff_disjoint_intrinsicInterior`.
* Full-dimensional relative interior remark and Theorem 4:
  `intrinsicInterior_eq_interior_of_affineSpan_eq_top`,
  `existsProperSeparatingHyperplane_iff_disjoint_interior`.
* Definition 4: `HasCodim`, `hasCodim_def`, `hasCodim_iff`.
* Theorem 5: `hasCodim_iff_eq_iInter_orthogonal` (stated uniformly for all
  `m : ℕ`, with `m = 0` corresponding to `V = ⊤`).
* Theorem 6 (`\label{th:linop}`, Equation (2.3) `\label{eq:linop}`) and Equation (2.4):
  `closure_range_eq_orthogonal_ker_adjoint`,
  `ker_eq_orthogonal_range_adjoint`, `ker_adjoint_eq_orthogonal_range`,
  `isCompl_closure_range_ker_adjoint`, `isCompl_ker_closure_range_adjoint`,
  `isCompl_ker_range_adjoint_of_finiteDimensional`, `exists_ker_ne_orthogonal_range`,
  `exists_not_isCompl_ker_range_adjoint`.

## Formalization Notes

* **Theorem 6 (`\label{th:linop}`, Equation (2.3) `\label{eq:linop}`), `arXiv:2302.07004v1`**:
  The second identity is printed as $\ker A = (\mathrm{range}\,A)^\perp$. When $H_1 \neq H_2$ the
  two sides live in different spaces ($\mathrm{range}\,A \subseteq H_2$ while $\ker A \subseteq
  H_1$), and even for $H_1 = H_2 = \mathbb{R}^2$ the non-self-adjoint shift $A(x_0, x_1) = (0, x_0)$
  satisfies $\ker A \neq (\mathrm{range}\,A)^\perp$ (`exists_ker_ne_orthogonal_range`). As the
  source proof indicates ("apply the first part to $A^*$ instead of $A$, use $A^{**} = A$ and take
  the orthogonal complement"), the intended identity is $\ker A = (\mathrm{range}\,A^*)^\perp$
  (`ker_eq_orthogonal_range_adjoint`), alongside $\ker A^* = (\mathrm{range}\,A)^\perp$
  (`ker_adjoint_eq_orthogonal_range`).
* **Equation (2.4), `arXiv:2302.07004v1`**:
  The second direct-sum decomposition is printed as $H_1 = \ker A \oplus \mathrm{range}\,A^*$
  without taking the topological closure of $\mathrm{range}\,A^*$. On $\ell^2(\mathbb{N},
  \mathbb{R})$, the bounded self-adjoint diagonal operator $(A x)_n = x_n / (n + 1)$ has
  $\ker A = \{0\}$ and dense but non-closed range, so $H_1 \neq \ker A \oplus \mathrm{range}\,A^*$
  (`exists_not_isCompl_ker_range_adjoint`). For arbitrary Hilbert spaces the sharp decomposition is
  $H_1 = \ker A \oplus \overline{\mathrm{range}}\,A^*$ (`isCompl_ker_closure_range_adjoint`), while
  when $H_2$ is finite-dimensional (the setting used in Section 4 of the paper)
  $\mathrm{range}\,A^*$ is automatically closed and $H_1 = \ker A \oplus \mathrm{range}\,A^*$ holds
  as written (`isCompl_ker_range_adjoint_of_finiteDimensional`).
-/

public section

noncomputable section

open AffineSubspace Filter InnerProductSpace Metric Set Submodule
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_07004

/-! ### Convex subdifferential and Fermat optimality conditions -/

/-- An extended-real-valued function `f : H → EReal` is proper if it takes at least one value
strictly below `⊤` and never takes the value `⊥`. -/
def IsProper {H : Type*} (f : H → EReal) : Prop :=
  (∃ x : H, f x ≠ ⊤) ∧ ∀ x : H, f x ≠ ⊥

/-- Definitional unfolding of `IsProper`. -/
theorem isProper_def {H : Type*} (f : H → EReal) :
    IsProper f = ((∃ x : H, f x ≠ ⊤) ∧ ∀ x : H, f x ≠ ⊥) := by
  rfl

/-- Characterization of `IsProper` by existence of a non-`⊤` value and absence of `⊥` values. -/
@[simp, grind =]
theorem isProper_iff {H : Type*} {f : H → EReal} :
    IsProper f ↔ (∃ x : H, f x ≠ ⊤) ∧ ∀ x : H, f x ≠ ⊥ := by
  rfl

/-- Every real-valued function on a normed additive group coerces to a proper extended-real
function. -/
theorem isProper_coe {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) :
    IsProper (fun x ↦ (g x : EReal)) :=
  ⟨⟨0, EReal.coe_ne_top (g 0)⟩, fun x ↦ EReal.coe_ne_bot (g x)⟩

/-- For a real-valued function `g` on a real inner product space `H`, `v` belongs to the convex
subdifferential of `g` at `x` with respect to the inner product pairing if and only if
`⟪v, y - x⟫_ℝ ≤ g y - g x` for every `y : H`. -/
theorem mem_subdifferential_coe_inner_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → ℝ) (x v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (g y : EReal)) x ↔
      ∀ y : H, ⟪v, y - x⟫_ℝ ≤ g y - g x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- If `g : H → ℝ` is convex on `H` and differentiable at `x` in a real Hilbert space `H`, then
its subdifferential at `x` is the singleton `{gradient g x}`. -/
theorem subdifferential_coe_eq_singleton_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ConvexOn ℝ Set.univ g) (hd : DifferentiableAt ℝ g x) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ (g y : EReal)) x =
      {gradient g x} := by
  let f : H → EReal := fun y ↦ (g y : EReal)
  have htoReal : (fun y ↦ (f y).toReal) = g := funext fun y ↦ EReal.toReal_coe (g y)
  have hd' : DifferentiableAt ℝ (fun y ↦ (f y).toReal) x := htoReal.symm ▸ hd
  refine Subset.antisymm (fun v hv ↦ ?_) (singleton_subset_iff.2 ?_)
  · have hdom : ∀ᶠ y in 𝓝 x, f y ≠ ⊤ := Eventually.of_forall fun y ↦ EReal.coe_ne_top (g y)
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv hdom hd'
    rw [htoReal] at hgrad
    exact mem_singleton_iff.2 hgrad.symm
  · have hepi : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      have hg_epi := convexOn_iff_convex_epigraph.1 hg
      convert hg_epi using 1
      ext p
      simp [f, EReal.coe_le_coe_iff]
    have hmem := TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun y ↦ EReal.coe_ne_bot (g y)) (EReal.coe_ne_top (g x)) hd'
    rwa [htoReal] at hmem

/-- Fermat's global optimality characterization: for a proper function `f : H → EReal` on a real
inner product space `H`, the set of global minimizers of `f` coincides with the set of points `x`
where `0` lies in the subdifferential of `f` at `x`. -/
theorem fermat_optimality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hf : IsProper f) :
    {x : H | ∀ y : H, f x ≤ f y} =
      {x : H | (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f x} := by
  ext x
  simp only [mem_ofPred_eq, TauCeti.mem_subdifferential_iff, map_zero, EReal.coe_zero, add_zero]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h.2.2⟩
  obtain ⟨x₀, hx₀⟩ := hf.1
  exact ⟨hf.2 x, ne_top_of_le_ne_top hx₀ (hmin x₀), hmin⟩

/-- A convex function `g : H → ℝ` on a real Hilbert space `H` that is differentiable at `x`
attains a global minimum at `x` if and only if `gradient g x = 0`. -/
theorem isMinOn_univ_iff_gradient_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ConvexOn ℝ Set.univ g) (hd : DifferentiableAt ℝ g x) :
    IsMinOn g Set.univ x ↔ gradient g x = 0 := by
  have hf : IsProper (fun y ↦ (g y : EReal)) := isProper_coe g
  have hmin_iff : IsMinOn g Set.univ x ↔
      x ∈ {z : H | ∀ y : H, (g z : EReal) ≤ (g y : EReal)} := by
    simp [isMinOn_univ_iff, EReal.coe_le_coe_iff]
  rw [hmin_iff, fermat_optimality hf, mem_ofPred_eq,
    subdifferential_coe_eq_singleton_gradient hg hd, mem_singleton_iff, eq_comm]

/-! ### Relative interior and proper hyperplane separation in Euclidean space -/

/-- In `EuclideanSpace ℝ (Fin n)`, a point `x` belongs to the relative interior of `C` if and only
if `x` lies in `affineSpan ℝ C` and some closed ball of positive radius around `x` meets
`affineSpan ℝ C` inside `C`. -/
theorem mem_intrinsicInterior_iff_closedBall {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ intrinsicInterior ℝ C ↔
      x ∈ affineSpan ℝ C ∧
        ∃ ε : ℝ, 0 < ε ∧
          Metric.closedBall x ε ∩ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) ⊆ C := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨r / 2, half_pos hr, fun y ⟨hyB, hyA⟩ ↦ hball ?_ hyA⟩
    exact (mem_closedBall.1 hyB).trans_lt (half_lt_self hr)
  · exact Filter.mem_of_superset (Metric.closedBall_mem_nhds x hε) fun y hy hyA ↦ hsub ⟨hy, hyA⟩

/-- The hyperplane `{z | ⟪a, z⟫_ℝ = β}` with nonzero normal `a` separates `C₁` and `C₂` if `C₁`
and `C₂` lie in opposite closed half-spaces determined by `(a, β)`. -/
def SeparatesHyperplane {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  a ≠ 0 ∧ (((∀ x ∈ C₁, ⟪a, x⟫_ℝ ≤ β) ∧ ∀ y ∈ C₂, β ≤ ⟪a, y⟫_ℝ) ∨
    ((∀ x ∈ C₁, β ≤ ⟪a, x⟫_ℝ) ∧ ∀ y ∈ C₂, ⟪a, y⟫_ℝ ≤ β))

/-- Definitional unfolding of `SeparatesHyperplane`. -/
theorem separatesHyperplane_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))) :
    SeparatesHyperplane a β C₁ C₂ =
      (a ≠ 0 ∧ (((∀ x ∈ C₁, ⟪a, x⟫_ℝ ≤ β) ∧ ∀ y ∈ C₂, β ≤ ⟪a, y⟫_ℝ) ∨
        ((∀ x ∈ C₁, β ≤ ⟪a, x⟫_ℝ) ∧ ∀ y ∈ C₂, ⟪a, y⟫_ℝ ≤ β))) := by
  rfl

/-- Characterization of `SeparatesHyperplane` via opposite closed half-space inclusions. -/
@[simp, grind =]
theorem separatesHyperplane_iff {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} :
    SeparatesHyperplane a β C₁ C₂ ↔
      a ≠ 0 ∧ (((∀ x ∈ C₁, ⟪a, x⟫_ℝ ≤ β) ∧ ∀ y ∈ C₂, β ≤ ⟪a, y⟫_ℝ) ∨
        ((∀ x ∈ C₁, β ≤ ⟪a, x⟫_ℝ) ∧ ∀ y ∈ C₂, ⟪a, y⟫_ℝ ≤ β)) := by
  rfl

/-- Hyperplane separation is symmetric in the two separated sets. -/
theorem SeparatesHyperplane.symm {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} (h : SeparatesHyperplane a β C₁ C₂) :
    SeparatesHyperplane a β C₂ C₁ :=
  ⟨h.1, h.2.elim (fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨h₂, h₁⟩) (fun ⟨h₁, h₂⟩ ↦ Or.inl ⟨h₂, h₁⟩)⟩

/-- The hyperplane `{z | ⟪a, z⟫_ℝ = β}` properly separates `C₁` and `C₂` if it separates them and
`C₁` and `C₂` are not both contained in `{z | ⟪a, z⟫_ℝ = β}`. -/
def SeparatesProperly {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  SeparatesHyperplane a β C₁ C₂ ∧
    ¬ (C₁ ⊆ {z | ⟪a, z⟫_ℝ = β} ∧ C₂ ⊆ {z | ⟪a, z⟫_ℝ = β})

/-- Definitional unfolding of `SeparatesProperly`. -/
theorem separatesProperly_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))) :
    SeparatesProperly a β C₁ C₂ =
      (SeparatesHyperplane a β C₁ C₂ ∧
        ¬ (C₁ ⊆ {z | ⟪a, z⟫_ℝ = β} ∧ C₂ ⊆ {z | ⟪a, z⟫_ℝ = β})) := by
  rfl

/-- Characterization of `SeparatesProperly` as separation not containing both sets in the
hyperplane. -/
@[simp, grind =]
theorem separatesProperly_iff {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} :
    SeparatesProperly a β C₁ C₂ ↔
      SeparatesHyperplane a β C₁ C₂ ∧
        ¬ (C₁ ⊆ {z | ⟪a, z⟫_ℝ = β} ∧ C₂ ⊆ {z | ⟪a, z⟫_ℝ = β}) := by
  rfl

/-- Proper hyperplane separation is symmetric in the two separated sets. -/
theorem SeparatesProperly.symm {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} (h : SeparatesProperly a β C₁ C₂) :
    SeparatesProperly a β C₂ C₁ :=
  ⟨h.1.symm, fun ⟨h₂, h₁⟩ ↦ h.2 ⟨h₁, h₂⟩⟩

/-- Sign-normalization for proper hyperplane separation: after possibly replacing `(a, β)` by
`(-a, -β)`, one may orient the half-spaces so that `⟪a, x⟫_ℝ ≤ β` on `C₁`, `β ≤ ⟪a, y⟫_ℝ` on `C₂`,
and at least one point of `C₁ ∪ C₂` lies strictly off the hyperplane. -/
theorem exists_separatesProperly_le_ge {n : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h : ∃ (a : EuclideanSpace ℝ (Fin n)) (β : ℝ), SeparatesProperly a β C₁ C₂) :
    ∃ (a : EuclideanSpace ℝ (Fin n)) (β : ℝ),
      a ≠ 0 ∧ (∀ x ∈ C₁, ⟪a, x⟫_ℝ ≤ β) ∧ (∀ y ∈ C₂, β ≤ ⟪a, y⟫_ℝ) ∧
        ∃ z ∈ C₁ ∪ C₂, ⟪a, z⟫_ℝ ≠ β := by
  obtain ⟨a, β, ⟨ha0, hhalf⟩, hnot⟩ := h
  have hoff : ∃ z ∈ C₁ ∪ C₂, ⟪a, z⟫_ℝ ≠ β := by
    by_contra! hall
    exact hnot ⟨fun x hx ↦ hall x (mem_union_left C₂ hx),
      fun y hy ↦ hall y (mem_union_right C₁ hy)⟩
  rcases hhalf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨a, β, ha0, h₁, h₂, hoff⟩
  · obtain ⟨z, hz, hzne⟩ := hoff
    refine ⟨-a, -β, neg_ne_zero.2 ha0, fun x hx ↦ ?_, fun y hy ↦ ?_, z, hz, ?_⟩
    · rw [inner_neg_left, neg_le_neg_iff]
      exact h₁ x hx
    · rw [inner_neg_left, neg_le_iff_add_nonneg]
      linarith [h₂ y hy]
    · rw [inner_neg_left]
      exact fun hneg ↦ hzne (neg_inj.1 hneg)

/-- Two subsets `C₁, C₂` of `EuclideanSpace ℝ (Fin n)` admit a properly separating hyperplane if
some nonzero normal `a` and level `β` separate `C₁` and `C₂` properly. -/
def ExistsProperSeparatingHyperplane {n : ℕ}
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (a : EuclideanSpace ℝ (Fin n)) (β : ℝ), SeparatesProperly a β C₁ C₂

/-- Definitional unfolding of `ExistsProperSeparatingHyperplane`. -/
theorem existsProperSeparatingHyperplane_def {n : ℕ}
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))) :
    ExistsProperSeparatingHyperplane C₁ C₂ =
      ∃ (a : EuclideanSpace ℝ (Fin n)) (β : ℝ), SeparatesProperly a β C₁ C₂ := by
  rfl

/-- Characterization of `ExistsProperSeparatingHyperplane`. -/
@[simp, grind =]
theorem existsProperSeparatingHyperplane_iff {n : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} :
    ExistsProperSeparatingHyperplane C₁ C₂ ↔
      ∃ (a : EuclideanSpace ℝ (Fin n)) (β : ℝ), SeparatesProperly a β C₁ C₂ := by
  rfl

/-- Existence of a properly separating hyperplane is symmetric in `C₁` and `C₂`. -/
theorem ExistsProperSeparatingHyperplane.symm {n : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h : ExistsProperSeparatingHyperplane C₁ C₂) :
    ExistsProperSeparatingHyperplane C₂ C₁ :=
  let ⟨a, β, hab⟩ := h
  ⟨a, β, hab.symm⟩

private lemma inner_eq_of_le_of_mem_intrinsicInterior {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {a w : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hle : ∀ x ∈ C, ⟪a, x⟫_ℝ ≤ β) (hw : w ∈ intrinsicInterior ℝ C) (hwβ : ⟪a, w⟫_ℝ = β)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) : ⟪a, x⟫_ℝ = β := by
  have hv : w - x ∈ (affineSpan ℝ C).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hw) hx
  obtain ⟨t, htC, htpos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hw hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have ht := hle _ htC
  rw [inner_add_right, inner_smul_right, inner_sub_right, hwβ] at ht
  have ht0 : 0 < t := htpos
  nlinarith [hle x hx]

private lemma convex_intrinsicInterior_of_convex {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C) :
    Convex ℝ (intrinsicInterior ℝ C) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    simpa [hab] using hy
  rcases eq_or_lt_of_le hb with rfl | hb'
  · rw [add_zero] at hab
    simpa [hab] using hx
  exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a, b, ha', hb', hab, rfl⟩

private lemma subset_closure_intrinsicInterior_of_convex {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C) (hne : C.Nonempty) :
    C ⊆ closure (intrinsicInterior ℝ C) := by
  obtain ⟨r₀, hr₀⟩ := hne.intrinsicInterior hC
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d : ℝ := ‖r₀ - x‖ + 1
  have hd : 0 < d := by positivity
  let t : ℝ := min (1 / 2) (ε / (2 * d))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z : EuclideanSpace ℝ (Fin n) := t • r₀ + (1 - t) • x
  have hz : z ∈ intrinsicInterior ℝ C :=
    hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hr₀
      (subset_intrinsicClosure hx) ⟨t, 1 - t, ht_pos, sub_pos.2 ht_lt, add_sub_cancel _ _, rfl⟩
  refine ⟨z, hz, ?_⟩
  have hsub : x - z = t • (x - r₀) := by
    dsimp [z]
    module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, norm_sub_rev]
  have htle : t ≤ ε / (2 * d) := min_le_right _ _
  have hnorm_lt : ‖r₀ - x‖ < 2 * d := by
    dsimp [d]
    linarith [norm_nonneg (r₀ - x)]
  calc
    t * ‖r₀ - x‖ ≤ ε / (2 * d) * ‖r₀ - x‖ :=
      mul_le_mul_of_nonneg_right htle (norm_nonneg _)
    _ < ε / (2 * d) * (2 * d) :=
      mul_lt_mul_of_pos_left hnorm_lt (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma existsProperSeparatingHyperplane_of_intrinsicInterior_le_lt {n : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    {a : EuclideanSpace ℝ (Fin n)} (ha0 : a ≠ 0)
    (hle : ∀ r₁ ∈ intrinsicInterior ℝ C₁, ∀ r₂ ∈ intrinsicInterior ℝ C₂, ⟪a, r₁⟫_ℝ ≤ ⟪a, r₂⟫_ℝ)
    (hlt : ∃ r₁ ∈ intrinsicInterior ℝ C₁, ∃ r₂ ∈ intrinsicInterior ℝ C₂, ⟪a, r₁⟫_ℝ < ⟪a, r₂⟫_ℝ) :
    ExistsProperSeparatingHyperplane C₁ C₂ := by
  have hcl₁ : C₁ ⊆ closure (intrinsicInterior ℝ C₁) :=
    subset_closure_intrinsicInterior_of_convex hC₁ hC₁ne
  have hcl₂ : C₂ ⊆ closure (intrinsicInterior ℝ C₂) :=
    subset_closure_intrinsicInterior_of_convex hC₂ hC₂ne
  have hstep₁ : ∀ x ∈ C₁, ∀ r₂ ∈ intrinsicInterior ℝ C₂, ⟪a, x⟫_ℝ ≤ ⟪a, r₂⟫_ℝ := by
    intro x hx r₂ hr₂
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) | ⟪a, z⟫_ℝ ≤ ⟪a, r₂⟫_ℝ} :=
      isClosed_le (by fun_prop) continuous_const
    exact closure_minimal (fun r₁ hr₁ ↦ hle r₁ hr₁ r₂ hr₂) hclosed (hcl₁ hx)
  have hstep₂ : ∀ x ∈ C₁, ∀ y ∈ C₂, ⟪a, x⟫_ℝ ≤ ⟪a, y⟫_ℝ := by
    intro x hx y hy
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) | ⟪a, x⟫_ℝ ≤ ⟪a, z⟫_ℝ} :=
      isClosed_le continuous_const (by fun_prop)
    exact closure_minimal (fun r₂ hr₂ ↦ hstep₁ x hx r₂ hr₂) hclosed (hcl₂ hy)
  obtain ⟨y₀, hy₀⟩ := hC₂ne
  let S : Set ℝ := (fun x ↦ ⟪a, x⟫_ℝ) '' C₁
  have hSbdd : BddAbove S := ⟨⟪a, y₀⟫_ℝ, by rintro _ ⟨x, hx, rfl⟩; exact hstep₂ x hx y₀ hy₀⟩
  have hSne : S.Nonempty := hC₁ne.image _
  let β : ℝ := sSup S
  refine ⟨a, β, ⟨⟨ha0, Or.inl ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩, ?_⟩⟩
  · exact le_csSup hSbdd (mem_image_of_mem _ hx)
  · exact csSup_le hSne (by rintro _ ⟨x, hx, rfl⟩; exact hstep₂ x hx y hy)
  · rintro ⟨hsub₁, hsub₂⟩
    obtain ⟨r₁, hr₁, r₂, hr₂, hrlt⟩ := hlt
    have h₁ : ⟪a, r₁⟫_ℝ = β := hsub₁ (intrinsicInterior_subset hr₁)
    have h₂ : ⟪a, r₂⟫_ℝ = β := hsub₂ (intrinsicInterior_subset hr₂)
    linarith

/-- Rockafellar's proper separation theorem in `EuclideanSpace ℝ (Fin n)`: two nonempty convex
sets `C₁` and `C₂` admit a properly separating hyperplane if and only if their relative interiors
are disjoint. -/
theorem existsProperSeparatingHyperplane_iff_disjoint_intrinsicInterior {n : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) :
    ExistsProperSeparatingHyperplane C₁ C₂ ↔
      Disjoint (intrinsicInterior ℝ C₁) (intrinsicInterior ℝ C₂) := by
  refine ⟨fun hsep ↦ ?_, fun hdisj ↦ ?_⟩
  · obtain ⟨a, β, _, hle₁, hge₂, z₀, hz₀, hz₀ne⟩ := exists_separatesProperly_le_ge hsep
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hwβ : ⟪a, w⟫_ℝ = β :=
      le_antisymm (hle₁ w (intrinsicInterior_subset hw₁)) (hge₂ w (intrinsicInterior_subset hw₂))
    have hall₁ : ∀ x ∈ C₁, ⟪a, x⟫_ℝ = β :=
      fun x hx ↦ inner_eq_of_le_of_mem_intrinsicInterior hle₁ hw₁ hwβ hx
    have hle₂' : ∀ y ∈ C₂, ⟪-a, y⟫_ℝ ≤ -β := fun y hy ↦ by
      rw [inner_neg_left, neg_le_iff_add_nonneg]
      linarith [hge₂ y hy]
    have hwβ' : ⟪-a, w⟫_ℝ = -β := by rw [inner_neg_left, hwβ]
    have hall₂ : ∀ y ∈ C₂, ⟪a, y⟫_ℝ = β := fun y hy ↦ by
      have hneg := inner_eq_of_le_of_mem_intrinsicInterior hle₂' hw₂ hwβ' hy
      rw [inner_neg_left] at hneg
      exact neg_inj.1 hneg
    rcases hz₀ with hz₀₁ | hz₀₂
    · exact hz₀ne (hall₁ z₀ hz₀₁)
    · exact hz₀ne (hall₂ z₀ hz₀₂)
  · let R₁ : Set (EuclideanSpace ℝ (Fin n)) := intrinsicInterior ℝ C₁
    let R₂ : Set (EuclideanSpace ℝ (Fin n)) := intrinsicInterior ℝ C₂
    have hR₁ne : R₁.Nonempty := hC₁ne.intrinsicInterior hC₁
    have hR₂ne : R₂.Nonempty := hC₂ne.intrinsicInterior hC₂
    have hR₁conv : Convex ℝ R₁ := convex_intrinsicInterior_of_convex hC₁
    have hR₂conv : Convex ℝ R₂ := convex_intrinsicInterior_of_convex hC₂
    let D : Set (EuclideanSpace ℝ (Fin n)) := R₁ - R₂
    have hDne : D.Nonempty := hR₁ne.sub hR₂ne
    have hDconv : Convex ℝ D := hR₁conv.sub hR₂conv
    have h0D : (0 : EuclideanSpace ℝ (Fin n)) ∉ D := hdisj.zero_notMem_sub_set
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := affineSpan ℝ D
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := A.direction
    by_cases h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ (A : Set (EuclideanSpace ℝ (Fin n)))
    · have hAW : (A : Set (EuclideanSpace ℝ (Fin n))) = (W : Set (EuclideanSpace ℝ (Fin n))) := by
        ext u
        change u ∈ A ↔ u ∈ A.direction
        constructor
        · intro hu
          simpa using AffineSubspace.vsub_mem_direction hu h0A
        · intro hu
          simpa using AffineSubspace.vadd_mem_of_mem_direction hu h0A
      let D' : Set W := ((↑) : W → EuclideanSpace ℝ (Fin n)) ⁻¹' D
      have hD'img : ((↑) : W → EuclideanSpace ℝ (Fin n)) '' D' = D := by
        refine Subset.antisymm (image_preimage_subset _ _) fun d hd ↦ ?_
        have hdW : d ∈ W := by
          have hdA : d ∈ (A : Set (EuclideanSpace ℝ (Fin n))) := subset_affineSpan ℝ D hd
          rwa [hAW] at hdA
        exact ⟨⟨d, hdW⟩, hd, rfl⟩
      have hD'conv : Convex ℝ D' := hDconv.linear_preimage W.subtype
      have h0D' : (0 : W) ∉ D' := fun h0 ↦ h0D h0
      have hD'span : affineSpan ℝ D' = ⊤ := by
        rw [eq_top_iff]
        intro w _
        have hwA : (w : EuclideanSpace ℝ (Fin n)) ∈ (A : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [hAW]
          exact w.2
        have hmap : (affineSpan ℝ D').map W.subtype.toAffineMap = A := by
          rw [AffineSubspace.map_span]
          exact congrArg (affineSpan ℝ) hD'img
        rw [← hmap] at hwA
        obtain ⟨w', hw', hweq⟩ := hwA
        have hww' : w' = w := Subtype.ext hweq
        exact hww' ▸ hw'
      have hD'int : (interior D').Nonempty :=
        hD'conv.interior_nonempty_iff_affineSpan_eq_top.2 hD'span
      have h0int : (0 : W) ∉ interior D' := fun h0 ↦ h0D' (interior_subset h0)
      obtain ⟨f, hf_lt⟩ :=
        geometric_hahn_banach_open_point hD'conv.interior isOpen_interior h0int
      have hf_neg : ∀ w ∈ interior D', f w < 0 := fun w hw ↦ by
        simpa using hf_lt w hw
      have hf_le : ∀ w ∈ D', f w ≤ 0 := by
        intro w hw
        have hcl : closure (interior D') = closure D' :=
          hD'conv.closure_interior_eq_closure_of_nonempty_interior hD'int
        refine closure_minimal (fun u hu ↦ (hf_neg u hu).le)
          (isClosed_Iic.preimage f.continuous) ?_
        rw [hcl]
        exact subset_closure hw
      obtain ⟨w₀, hw₀int⟩ := hD'int
      have hw₀neg : f w₀ < 0 := hf_neg w₀ hw₀int
      let w_a : W := (InnerProductSpace.toDual ℝ W).symm f
      have hwa_apply : ∀ w : W, ⟪(w_a : EuclideanSpace ℝ (Fin n)), (w : EuclideanSpace ℝ (Fin n))⟫_ℝ
          = f w := fun w ↦ by
        change ⟪w_a, w⟫_ℝ = f w
        exact toDual_symm_apply
      let a : EuclideanSpace ℝ (Fin n) := (w_a : EuclideanSpace ℝ (Fin n))
      have ha0 : a ≠ 0 := by
        intro ha
        have hzero : ⟪a, (w₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by simp [ha]
        rw [hwa_apply w₀] at hzero
        linarith
      have hw₀D : (w₀ : EuclideanSpace ℝ (Fin n)) ∈ D := interior_subset (s := D') hw₀int
      obtain ⟨r₁₀, hr₁₀, r₂₀, hr₂₀, hrsub⟩ := Set.mem_sub.1 hw₀D
      refine existsProperSeparatingHyperplane_of_intrinsicInterior_le_lt hC₁ne hC₂ne hC₁ hC₂ ha0
        (fun r₁ hr₁ r₂ hr₂ ↦ ?_) ⟨r₁₀, hr₁₀, r₂₀, hr₂₀, ?_⟩
      · have hd : r₁ - r₂ ∈ D := sub_mem_sub hr₁ hr₂
        have hdW : r₁ - r₂ ∈ W := by
          have hdA : r₁ - r₂ ∈ (A : Set (EuclideanSpace ℝ (Fin n))) := subset_affineSpan ℝ D hd
          rwa [hAW] at hdA
        have hle0 : ⟪a, r₁ - r₂⟫_ℝ ≤ 0 := by
          rw [show r₁ - r₂ = ((⟨r₁ - r₂, hdW⟩ : W) : EuclideanSpace ℝ (Fin n)) from rfl,
            hwa_apply]
          exact hf_le ⟨r₁ - r₂, hdW⟩ hd
        rw [inner_sub_right] at hle0
        linarith
      · have hlt0 : ⟪a, r₁₀ - r₂₀⟫_ℝ < 0 := by
          rw [hrsub, hwa_apply w₀]
          exact hw₀neg
        rw [inner_sub_right] at hlt0
        linarith
    · obtain ⟨d₀, hd₀⟩ := hDne
      have hd₀A : d₀ ∈ A := subset_affineSpan ℝ D hd₀
      let v : EuclideanSpace ℝ (Fin n) := d₀ - W.starProjection d₀
      have hv_orth : v ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal d₀
      have hv0 : v ≠ 0 := by
        intro hv
        have hd₀W : d₀ ∈ W := by
          have heq : d₀ = W.starProjection d₀ := sub_eq_zero.1 hv
          rw [heq]
          exact Submodule.starProjection_apply_mem W d₀
        have h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ A := by
          have hmem := AffineSubspace.vadd_mem_of_mem_direction (neg_mem hd₀W) hd₀A
          simpa using hmem
        exact h0A h0mem
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv0)
      have hv_const : ∀ u ∈ A, ⟪v, u⟫_ℝ = ‖v‖ ^ 2 := by
        intro u hu
        have hu_sub : u - d₀ ∈ W := AffineSubspace.vsub_mem_direction hu hd₀A
        have horth₁ : ⟪v, u - d₀⟫_ℝ = 0 :=
          (W.mem_orthogonal' v).1 hv_orth (u - d₀) hu_sub
        have horth₂ : ⟪v, W.starProjection d₀⟫_ℝ = 0 :=
          (W.mem_orthogonal' v).1 hv_orth _ (Submodule.starProjection_apply_mem W d₀)
        have hu_eq : u = v + W.starProjection d₀ + (u - d₀) := by
          dsimp [v]
          abel
        rw [hu_eq, inner_add_right, inner_add_right, horth₁, horth₂, add_zero, add_zero,
          real_inner_self_eq_norm_sq]
      obtain ⟨r₁₀, hr₁₀, r₂₀, hr₂₀, -⟩ := Set.mem_sub.1 hd₀
      refine existsProperSeparatingHyperplane_of_intrinsicInterior_le_lt hC₁ne hC₂ne hC₁ hC₂
        (neg_ne_zero.2 hv0) (fun r₁ hr₁ r₂ hr₂ ↦ ?_) ⟨r₁₀, hr₁₀, r₂₀, hr₂₀, ?_⟩
      · have hval := hv_const (r₁ - r₂) (subset_affineSpan ℝ D (sub_mem_sub hr₁ hr₂))
        rw [inner_sub_right] at hval
        rw [inner_neg_left, inner_neg_left]
        linarith
      · have hval := hv_const (r₁₀ - r₂₀) (subset_affineSpan ℝ D (sub_mem_sub hr₁₀ hr₂₀))
        rw [inner_sub_right] at hval
        rw [inner_neg_left, inner_neg_left]
        linarith

/-- If a subset `C` of `EuclideanSpace ℝ (Fin n)` spans the whole ambient space affinely, then its
relative interior agrees with its ordinary topological interior. -/
theorem intrinsicInterior_eq_interior_of_affineSpan_eq_top {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hAff : affineSpan ℝ C = ⊤) :
    intrinsicInterior ℝ C = interior C := by
  refine Subset.antisymm (fun x hx ↦ ?_) interior_subset_intrinsicInterior
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, hAff] at hx
  exact mem_interior_iff_mem_nhds.2 (hx.2.mono fun y hy ↦ hy (AffineSubspace.mem_top ℝ _ y))

/-- Full-dimensional convex proper separation in `EuclideanSpace ℝ (Fin n)`: two nonempty convex
sets `C₁` and `C₂` with full affine span admit a properly separating hyperplane if and only if
their interiors are disjoint. -/
theorem existsProperSeparatingHyperplane_iff_disjoint_interior {n : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (hAff₁ : affineSpan ℝ C₁ = ⊤) (hAff₂ : affineSpan ℝ C₂ = ⊤) :
    ExistsProperSeparatingHyperplane C₁ C₂ ↔ Disjoint (interior C₁) (interior C₂) := by
  rw [← intrinsicInterior_eq_interior_of_affineSpan_eq_top hAff₁,
    ← intrinsicInterior_eq_interior_of_affineSpan_eq_top hAff₂]
  exact existsProperSeparatingHyperplane_iff_disjoint_intrinsicInterior hC₁ne hC₂ne hC₁ hC₂

/-! ### Direct sum decompositions, codimension, and adjoint operators in Hilbert spaces -/

/-- A closed subspace `V` of a real inner product space `H` has finite codimension `m` if `H`
decomposes as the direct sum of `V` and an `m`-dimensional algebraic complement `W`. -/
def HasCodim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) (m : ℕ) : Prop :=
  IsClosed (V : Set H) ∧
    ∃ W : Submodule ℝ H, IsCompl V W ∧ FiniteDimensional ℝ W ∧ Module.finrank ℝ W = m

/-- Definitional unfolding of `HasCodim`. -/
theorem hasCodim_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) (m : ℕ) :
    HasCodim V m =
      (IsClosed (V : Set H) ∧
        ∃ W : Submodule ℝ H, IsCompl V W ∧ FiniteDimensional ℝ W ∧ Module.finrank ℝ W = m) := by
  rfl

/-- Characterization of `HasCodim` via existence of an `m`-dimensional direct-sum complement. -/
@[simp, grind =]
theorem hasCodim_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : Submodule ℝ H} {m : ℕ} :
    HasCodim V m ↔
      IsClosed (V : Set H) ∧
        ∃ W : Submodule ℝ H, IsCompl V W ∧ FiniteDimensional ℝ W ∧ Module.finrank ℝ W = m := by
  rfl

/-- A closed subspace `V` of a real Hilbert space `H` has codimension `m` if and only if `V` is the
intersection of the orthogonal hyperplanes of `m` linearly independent vectors in `H`. -/
theorem hasCodim_iff_eq_iInter_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {V : Submodule ℝ H}
    (hV : IsClosed (V : Set H)) (m : ℕ) :
    HasCodim V m ↔
      ∃ b : Fin m → H, LinearIndependent ℝ b ∧
        (V : Set H) = ⋂ i : Fin m, {x : H | ⟪b i, x⟫_ℝ = 0} := by
  have : CompleteSpace V := hV.completeSpace_coe
  refine ⟨fun ⟨_, W, hVW, hWfin, hWdim⟩ ↦ ?_, fun ⟨b, hbind, hVeq⟩ ↦ ?_⟩
  · let e : W ≃ₗ[ℝ] Vᗮ :=
      (Submodule.quotientEquivOfIsCompl V W hVW).symm.trans
        (Submodule.quotientEquivOfIsCompl V Vᗮ V.isCompl_orthogonal)
    have : FiniteDimensional ℝ Vᗮ := Module.Finite.equiv e
    have hVorth_dim : Module.finrank ℝ Vᗮ = m := e.finrank_eq.symm.trans hWdim
    let B : Module.Basis (Fin m) ℝ Vᗮ := Module.finBasisOfFinrankEq ℝ Vᗮ hVorth_dim
    let b : Fin m → H := fun i ↦ (B i : H)
    have hbind : LinearIndependent ℝ b :=
      B.linearIndependent.map' Vᗮ.subtype Vᗮ.ker_subtype
    refine ⟨b, hbind, Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · rw [mem_iInter]
      intro i
      rw [mem_ofPred_eq]
      exact (V.mem_orthogonal' (B i : H)).1 (B i).2 x hx
    · rw [mem_iInter] at hx
      have hx_orth : x ∈ Vᗮᗮ := by
        rw [Vᗮ.mem_orthogonal]
        intro u hu
        let u' : Vᗮ := ⟨u, hu⟩
        have hu_sum : u = ∑ i : Fin m, B.repr u' i • b i := by
          have hrepr : ∑ i : Fin m, B.repr u' i • B i = u' := B.sum_repr u'
          have hval := congrArg (Vᗮ.subtype : Vᗮ →ₗ[ℝ] H) hrepr
          rw [map_sum] at hval
          exact hval.symm
        rw [hu_sum, sum_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hxi : ⟪b i, x⟫_ℝ = 0 := hx i
        rw [inner_smul_left, RCLike.conj_to_real, hxi, mul_zero]
      rwa [V.orthogonal_orthogonal] at hx_orth
  · let W : Submodule ℝ H := Submodule.span ℝ (Set.range b)
    have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hWdim : Module.finrank ℝ W = m :=
      (finrank_span_eq_card hbind).trans (Fintype.card_fin m)
    have hVW_orth : V = Wᗮ := by
      apply SetLike.coe_injective
      rw [hVeq]
      ext x
      simp only [SetLike.mem_coe, W.mem_orthogonal, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hx w hw ↦ ?_, fun hx i ↦ hx (b i) (Submodule.subset_span ⟨i, rfl⟩)⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        exact hx i
      · exact inner_zero_left x
      · intro u₁ u₂ _ _ ih₁ ih₂
        rw [inner_add_left, ih₁, ih₂, add_zero]
      · intro c u _ ih
        rw [inner_smul_left, RCLike.conj_to_real, ih, mul_zero]
    have hWclosed : IsClosed (W : Set H) := W.isClosed_of_finiteDimensional
    have : CompleteSpace W := hWclosed.completeSpace_coe
    refine ⟨hV, W, ?_, hWfin, hWdim⟩
    rw [hVW_orth]
    exact W.isCompl_orthogonal.symm

/-- For a bounded linear operator `A : H₁ →L[ℝ] H₂` between real Hilbert spaces, the topological
closure of the range of `A` equals the orthogonal complement of the kernel of its adjoint. -/
theorem closure_range_eq_orthogonal_ker_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) :
    A.range.topologicalClosure = (ContinuousLinearMap.adjoint A).kerᗮ := by
  have h := ContinuousLinearMap.orthogonal_ker (ContinuousLinearMap.adjoint A)
  rwa [ContinuousLinearMap.adjoint_adjoint, eq_comm] at h

/-- For a bounded linear operator `A : H₁ →L[ℝ] H₂` between real Hilbert spaces, the kernel of `A`
equals the orthogonal complement of the range of its adjoint. -/
theorem ker_eq_orthogonal_range_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) :
    A.ker = (ContinuousLinearMap.adjoint A).rangeᗮ := by
  have h := ContinuousLinearMap.orthogonal_range (ContinuousLinearMap.adjoint A)
  rwa [ContinuousLinearMap.adjoint_adjoint, eq_comm] at h

/-- For a bounded linear operator `A : H₁ →L[ℝ] H₂` between real Hilbert spaces, the kernel of the
adjoint of `A` equals the orthogonal complement of the range of `A`. -/
theorem ker_adjoint_eq_orthogonal_range {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) :
    (ContinuousLinearMap.adjoint A).ker = A.rangeᗮ :=
  (ContinuousLinearMap.orthogonal_range A).symm

/-- For a bounded linear operator `A : H₁ →L[ℝ] H₂` between real Hilbert spaces, `H₂` decomposes as
the direct sum of the topological closure of `A.range` and `(ContinuousLinearMap.adjoint A).ker`. -/
theorem isCompl_closure_range_ker_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) :
    IsCompl A.range.topologicalClosure (ContinuousLinearMap.adjoint A).ker := by
  have hcl : IsClosed ((ContinuousLinearMap.adjoint A).ker : Set H₂) :=
    ContinuousLinearMap.isClosed_ker (ContinuousLinearMap.adjoint A)
  have : CompleteSpace (ContinuousLinearMap.adjoint A).ker := hcl.completeSpace_coe
  rw [closure_range_eq_orthogonal_ker_adjoint A]
  exact ((ContinuousLinearMap.adjoint A).ker).isCompl_orthogonal.symm

/-- For a bounded linear operator `A : H₁ →L[ℝ] H₂` between real Hilbert spaces, `H₁` decomposes as
the direct sum of `A.ker` and the topological closure of
`(ContinuousLinearMap.adjoint A).range`. -/
theorem isCompl_ker_closure_range_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) :
    IsCompl A.ker (ContinuousLinearMap.adjoint A).range.topologicalClosure := by
  simpa [ContinuousLinearMap.adjoint_adjoint] using
    (isCompl_closure_range_ker_adjoint (ContinuousLinearMap.adjoint A)).symm

/-- When the codomain `H₂` is finite-dimensional, `(ContinuousLinearMap.adjoint A).range` is closed,
so `H₁` decomposes directly as `A.ker` and `(ContinuousLinearMap.adjoint A).range` without taking a
topological closure. -/
theorem isCompl_ker_range_adjoint_of_finiteDimensional {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (A : H₁ →L[ℝ] H₂) :
    IsCompl A.ker (ContinuousLinearMap.adjoint A).range := by
  have hfin : FiniteDimensional ℝ (ContinuousLinearMap.adjoint A).range :=
    LinearMap.finiteDimensional_range (ContinuousLinearMap.adjoint A).toLinearMap
  have hcl : IsClosed ((ContinuousLinearMap.adjoint A).range : Set H₁) :=
    (ContinuousLinearMap.adjoint A).range.isClosed_of_finiteDimensional
  have htop : (ContinuousLinearMap.adjoint A).range.topologicalClosure =
      (ContinuousLinearMap.adjoint A).range :=
    SetLike.coe_injective hcl.closure_eq
  simpa [htop] using isCompl_ker_closure_range_adjoint A

/-- Even on `EuclideanSpace ℝ (Fin 2)`, there exists a bounded linear operator `A` whose kernel does
not equal the orthogonal complement of `A.range` (the orthogonal complement of `A.range` is instead
`(ContinuousLinearMap.adjoint A).ker`). -/
theorem exists_ker_ne_orthogonal_range :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), A.ker ≠ A.rangeᗮ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight e₁
  refine ⟨A, fun h ↦ ?_⟩
  have he₀_orth : e₀ ∈ A.rangeᗮ := by
    rw [A.range.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    change ⟪A x, e₀⟫_ℝ = 0
    simp only [A, ContinuousLinearMap.smulRight_apply, inner_smul_left, RCLike.conj_to_real]
    have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by
      simp [e₀, e₁, PiLp.inner_apply]
    rw [he₁₀, mul_zero]
  have he₀_ker : e₀ ∈ A.ker := h.symm ▸ he₀_orth
  rw [LinearMap.mem_ker] at he₀_ker
  have h10 : (1 : ℝ) = 0 := by
    have hval := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) he₀_ker) 1
    simp [A, e₀, e₁] at hval
  exact one_ne_zero h10

private lemma diagInvSucc_norm_le (c : ℝ) (n : ℕ) :
    ‖c / ((n : ℝ) + 1)‖ ≤ ‖c‖ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [norm_div, Real.norm_eq_abs (n + 1 : ℝ), abs_of_pos (by positivity)]
  exact div_le_self (norm_nonneg c) hn1

private lemma diagInvSucc_memℓp (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ x n / ((n : ℝ) + 1)) 2 :=
  (lp.memℓp x).mono' fun n ↦ diagInvSucc_norm_le (x n) n

private def diagInvSuccCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ x n / ((n : ℝ) + 1), diagInvSucc_memℓp x⟩
      map_add' := fun x y ↦ by
        ext n
        change (x n + y n) / ((n : ℝ) + 1) = x n / ((n : ℝ) + 1) + y n / ((n : ℝ) + 1)
        exact add_div (x n) (y n) ((n : ℝ) + 1)
      map_smul' := fun c x ↦ by
        ext n
        change (c * x n) / ((n : ℝ) + 1) = c * (x n / ((n : ℝ) + 1))
        exact mul_div_assoc c (x n) ((n : ℝ) + 1) }
    1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) fun n ↦ diagInvSucc_norm_le (x n) n

/-- On the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, there exists a bounded
self-adjoint injective linear operator `A` whose kernel and adjoint range do not span the whole
space because `(ContinuousLinearMap.adjoint A).range` is dense but not closed. -/
theorem exists_not_isCompl_ker_range_adjoint :
    ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      ¬ IsCompl A.ker (ContinuousLinearMap.adjoint A).range := by
  let A := diagInvSuccCLM
  have hA_apply : ∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ), (A x) n = x n / ((n : ℝ) + 1) :=
    fun _ _ ↦ rfl
  have hSymm : (A : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).IsSymmetric := by
    intro x y
    change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1 with n
    simp only [hA_apply, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hAdj : ContinuousLinearMap.adjoint A = A := hSymm.clm_adjoint_eq
  have hKer : A.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hAx : A x = 0 := hx
    ext n
    have hxn : (A x) n = 0 := by
      rw [hAx]
      rfl
    rw [hA_apply, div_eq_zero_iff] at hxn
    exact hxn.resolve_right (by positivity)
  have hy_mem : Memℓp (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 2 := by
    refine memℓp_gen ?_
    have hsum : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (_root_.summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine hsum.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hpos),
      Real.rpow_two, Nat.cast_add, Nat.cast_one, one_div_pow]
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), hy_mem⟩
  have hy_not_range : y ∉ A.range := by
    rintro ⟨x, hx⟩
    have hx1 : ∀ n : ℕ, x n = 1 := by
      intro n
      have hn : (A x) n = y n := congrFun (congrArg Subtype.val hx) n
      change x n / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) at hn
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact (div_left_inj₀ hne).1 hn
    have hsum := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine hsum.congr fun n ↦ ?_
      simp [hx1 n]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst.tendsto_atTop_zero)
  refine ⟨A, fun hCompl ↦ hy_not_range ?_⟩
  have hsup := hCompl.sup_eq_top
  rw [hKer, hAdj, bot_sup_eq] at hsup
  rw [hsup]
  exact Submodule.mem_top

end Papers.arxiv_2302_07004
