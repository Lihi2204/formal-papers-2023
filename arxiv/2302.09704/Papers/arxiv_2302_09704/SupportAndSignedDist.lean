module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Guthrie, "A Differentiable Signed
   Distance Representation for Continuous Collision Avoidance in Optimization-Based Motion
   Planning", arXiv:2302.09704 (v1), https://arxiv.org/abs/2302.09704, DOI:
   https://doi.org/10.1109/CDC51059.2022.9992439. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.TranslationalSignedDistance
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Support Functions, Cost Functions, and Signed Distance

This module formalizes the foundational definitions and background lemmas of James Guthrie,
"A Differentiable Signed Distance Representation for Continuous Collision Avoidance in
Optimization-Based Motion Planning" (`arXiv:2302.09704v1`, Section II and Appendix A) by
specializing `PaperLib.Geometry.Convex.TranslationalSignedDistance` to
`EuclideanSpace ℝ (Fin n)`:

- Euclidean support (`supportFun`, $\sigma_{\mathcal{S}}(c) = \sup_{x \in \mathcal{S}} c^T x$) and
  cost (`costFun`, $\mu_{\mathcal{S}}(c) = \inf_{x \in \mathcal{S}} c^T x$) functions on
  `EuclideanSpace ℝ (Fin n)`, their boundedness (`bddAbove_inner_image`, `bddBelow_inner_image`)
  and directional-boundedness API (`*_of_bddAbove`, `*_of_bddBelow`), and a bridge to
  `ConvexBody.innerSupportFun`.
- Scaling, matrix linear transformation (`inner_toEuclideanLin_left`,
  `inner_toEuclideanLin_right`, `mul_toEuclideanLin_apply`, `one_toEuclideanLin_apply`,
  `supportFun_image_toEuclideanLin`, `costFun_image_toEuclideanLin`), translation, Minkowski sum,
  and finite convex-hull identities for `supportFun` and `costFun`.
- Set distance `setDist`, frontier-interior identity `diff_frontier_eq_interior`, literal
  penetration depth `penetrationDepth`
  ($\mathrm{pen}(\mathcal{V}, \mathcal{O}) =
  \inf \{ \|v\| \mid (\mathcal{V} + v) \cap \mathrm{int}(\mathcal{O}) = \emptyset \}$),
  signed distance `signedDist`
  ($\mathrm{sd}(\mathcal{V}, \mathcal{O}) = \mathrm{dist}(\mathcal{V}, \mathcal{O}) -
  \mathrm{pen}(\mathcal{V}, \mathcal{O})$), and comparison/regularity-equivalence bridges to
  `Convex.penetrationDepth` and `Convex.signedDist`.
- Exact signed distance between parallel halfspaces, subset
  antitonicity, and the directional lower bound
  $\mathrm{sd}(\mathcal{C}, \mathcal{D}) \ge \mu_{\mathcal{C}}(c) - \sigma_{\mathcal{D}}(c)$
  (`costFun_sub_supportFun_le_signedDist_of_bdd`, `costFun_sub_supportFun_le_signedDist`).

## Source correspondence

Read against `arXiv:2302.09704v1`:
- `sections/preliminary.tex` (Eqs. 1–5): `setDist`,
  `penetrationDepth`, `signedDist`, `supportFun`, `costFun`, and support/cost calculus.
- `sections/preliminary.tex`, `sections/solution.tex`, and `sections/appendix_proofs.tex`:
  `\label{lem:sd_halfplane}`, and `\label{lem:sd_cost_minus_support}`.

## Formalization notes

See `Papers/arxiv_2302_09704/README.md` for formalization notes covering this paper.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09704

open Set Metric
open scoped Matrix Pointwise RealInnerProductSpace

/-! ### 1. Support and cost functions on Euclidean space -/

section SupportAndCost

variable {n : ℕ}

private lemma bddAbove_inner_swap {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hS : BddAbove ((fun x ↦ inner ℝ c x) '' S)) :
    BddAbove ((fun x ↦ ⟪x, c⟫) '' S) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, c⟫) = fun x ↦ inner ℝ c x :=
    funext fun x ↦ real_inner_comm c x
  rwa [heq]

/-- The Euclidean support function $\sigma_{\mathcal{S}}(c) = \sup_{x \in \mathcal{S}} c^T x$
of a subset $\mathcal{S} \subseteq \mathbb{R}^n$ in direction $c \in \mathbb{R}^n$. -/
public abbrev supportFun {n : ℕ} := Convex.supportFun (E := EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    supportFun S c = sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' S) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, c⟫) = fun x ↦ inner ℝ c x :=
    funext fun x ↦ real_inner_comm c x
  exact (Convex.supportFun_def S c).trans (by rw [heq])

/-- The Euclidean cost function $\mu_{\mathcal{S}}(c) = \inf_{x \in \mathcal{S}} c^T x$
of a subset $\mathcal{S} \subseteq \mathbb{R}^n$ in direction $c \in \mathbb{R}^n$. -/
public abbrev costFun {n : ℕ} := Convex.costFun (E := EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `costFun`. -/
theorem costFun_def (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    costFun S c = sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' S) :=
  Convex.costFun_def S c

/-- Bridge between `supportFun` on a `ConvexBody` carrier and `ConvexBody.innerSupportFun`. -/
theorem supportFun_coe_convexBody (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (K : Set (EuclideanSpace ℝ (Fin n))) c = K.innerSupportFun c :=
  Convex.supportFun_eq_innerSupportFun K c

/-- For a bounded set `S`, the image `{inner ℝ c x | x ∈ S}` is bounded above. -/
theorem bddAbove_inner_image {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' S) := by
  have h := Convex.bddAbove_inner_image hS c
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, c⟫) = fun x ↦ inner ℝ c x :=
    funext fun x ↦ real_inner_comm c x
  rwa [heq] at h

/-- For a bounded set `S`, the image `{inner ℝ c x | x ∈ S}` is bounded below. -/
theorem bddBelow_inner_image {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin n)) :
    BddBelow ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' S) :=
  Convex.bddBelow_inner_image hS c

/-- Every point `x ∈ S` satisfies `inner ℝ c x ≤ supportFun S c` whenever the directional image
is bounded above. -/
theorem inner_le_supportFun_of_bddAbove {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hS : BddAbove ((fun x ↦ inner ℝ c x) '' S))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    inner ℝ c x ≤ supportFun S c := by
  rw [real_inner_comm]
  exact Convex.inner_le_supportFun_of_bddAbove (bddAbove_inner_swap hS) hx

/-- Every point `x ∈ S` of a bounded set satisfies `inner ℝ c x ≤ supportFun S c`. -/
theorem inner_le_supportFun {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    inner ℝ c x ≤ supportFun S c := by
  rw [real_inner_comm]
  exact Convex.inner_le_supportFun hS hx c

/-- Every point `x ∈ S` satisfies `costFun S c ≤ inner ℝ c x` whenever the directional image
is bounded below. -/
theorem costFun_le_inner_of_bddBelow {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hS : BddBelow ((fun x ↦ inner ℝ c x) '' S))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    costFun S c ≤ inner ℝ c x :=
  Convex.costFun_le_inner_of_bddBelow hS hx

/-- Every point `x ∈ S` of a bounded set satisfies `costFun S c ≤ inner ℝ c x`. -/
theorem costFun_le_inner {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    costFun S c ≤ inner ℝ c x :=
  Convex.costFun_le_inner_of_bddBelow (Convex.bddBelow_inner_image hS c) hx

/-- `supportFun S c ≤ u` iff `inner ℝ c x ≤ u` for all `x ∈ S`, when `S` is nonempty and
bounded above in direction `c`. -/
theorem supportFun_le_iff_of_bddAbove {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hSne : S.Nonempty)
    (hS : BddAbove ((fun x ↦ inner ℝ c x) '' S)) (u : ℝ) :
    supportFun S c ≤ u ↔ ∀ x ∈ S, inner ℝ c x ≤ u := by
  rw [Convex.supportFun_le_iff_of_bddAbove hSne (bddAbove_inner_swap hS) (a := u)]
  exact forall₂_congr fun x _ ↦ by rw [real_inner_comm]

/-- `supportFun S c ≤ u` iff `inner ℝ c x ≤ u` for all `x ∈ S`, when `S` is nonempty
and bounded. -/
theorem supportFun_le_iff {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty)
    (hSbdd : Bornology.IsBounded S) (c : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    supportFun S c ≤ u ↔ ∀ x ∈ S, inner ℝ c x ≤ u := by
  rw [Convex.supportFun_le_iff hSne hSbdd (u := c) (c := u)]
  exact forall₂_congr fun x _ ↦ by rw [real_inner_comm]

/-- `u ≤ costFun S c` iff `u ≤ inner ℝ c x` for all `x ∈ S`, when `S` is nonempty and
bounded below in direction `c`. -/
theorem le_costFun_iff_of_bddBelow {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hSne : S.Nonempty)
    (hS : BddBelow ((fun x ↦ inner ℝ c x) '' S)) (u : ℝ) :
    u ≤ costFun S c ↔ ∀ x ∈ S, u ≤ inner ℝ c x :=
  Convex.le_costFun_iff_of_bddBelow hSne hS

/-- `u ≤ costFun S c` iff `u ≤ inner ℝ c x` for all `x ∈ S`, when `S` is nonempty
and bounded. -/
theorem le_costFun_iff {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty)
    (hSbdd : Bornology.IsBounded S) (c : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    u ≤ costFun S c ↔ ∀ x ∈ S, u ≤ inner ℝ c x :=
  Convex.le_costFun_iff_of_bddBelow hSne (Convex.bddBelow_inner_image hSbdd c)

/-- Monotonicity of `supportFun` with respect to set inclusion. -/
theorem supportFun_mono {S T : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty)
    (hTbdd : Bornology.IsBounded T) (hST : S ⊆ T) (c : EuclideanSpace ℝ (Fin n)) :
    supportFun S c ≤ supportFun T c :=
  Convex.supportFun_mono hSne hTbdd hST c

/-- Antitonicity of `costFun` with respect to set inclusion. -/
theorem costFun_anti {S T : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty)
    (hTbdd : Bornology.IsBounded T) (hST : S ⊆ T) (c : EuclideanSpace ℝ (Fin n)) :
    costFun T c ≤ costFun S c :=
  Convex.costFun_anti hSne hTbdd hST c

/-- Relation $\mu_{\mathcal{S}}(c) = -\sigma_{\mathcal{S}}(-c)$ between cost and support
functions. -/
theorem costFun_eq_neg_supportFun_neg (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) :
    costFun S c = -supportFun S (-c) :=
  Convex.costFun_eq_neg_supportFun_neg S c

/-- Relation $\sigma_{\mathcal{S}}(c) = -\mu_{\mathcal{S}}(-c)$ between support and cost
functions. -/
theorem supportFun_eq_neg_costFun_neg (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun S c = -costFun S (-c) :=
  Convex.supportFun_eq_neg_costFun_neg S c

/-- Attainment of `supportFun` on a nonempty compact set. -/
theorem exists_mem_inner_eq_supportFun {S : Set (EuclideanSpace ℝ (Fin n))}
    (hScpt : IsCompact S) (hSne : S.Nonempty) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ x ∈ S, inner ℝ c x = supportFun S c := by
  obtain ⟨x, hx, hxc⟩ := Convex.exists_mem_inner_eq_supportFun hScpt hSne c
  exact ⟨x, hx, (real_inner_comm x c).trans hxc⟩

/-- Attainment of `costFun` on a nonempty compact set. -/
theorem exists_mem_inner_eq_costFun {S : Set (EuclideanSpace ℝ (Fin n))}
    (hScpt : IsCompact S) (hSne : S.Nonempty) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ x ∈ S, inner ℝ c x = costFun S c :=
  Convex.exists_mem_inner_eq_costFun hScpt hSne c

end SupportAndCost

/-! ### 2. Matrix action and calculus of support/cost functions (Proposition 1) -/

section SupportCostCalculus

/-- Over `ℝ`, the adjoint of `Matrix.toEuclideanLin R` is `Matrix.toEuclideanLin Rᵀ`. -/
theorem adjoint_toEuclideanLin_real {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.adjoint (Matrix.toEuclideanLin R) = Matrix.toEuclideanLin Rᵀ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint R).symm

/-- Adjoint inner-product identity $\langle c, R x \rangle = \langle R^T c, x \rangle$ via
`Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_left {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ c (Matrix.toEuclideanLin R x) = inner ℝ (Matrix.toEuclideanLin Rᵀ c) x := by
  rw [← LinearMap.adjoint_inner_left, adjoint_toEuclideanLin_real]

/-- Right adjoint identity $\langle R x, y \rangle = \langle x, R^T y \rangle$ via
`Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_right {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (Matrix.toEuclideanLin R x) y = inner ℝ x (Matrix.toEuclideanLin Rᵀ y) := by
  rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]

/-- Matrix multiplication action under `Matrix.toEuclideanLin`. -/
theorem mul_toEuclideanLin_apply {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- Identity matrix acts as identity under `Matrix.toEuclideanLin`. -/
theorem one_toEuclideanLin_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- **Proposition 1 (Scaling, support)**: $\sigma_{k\mathcal{A}}(c) = k\sigma_{\mathcal{A}}(c)$
for $k \ge 0$. -/
theorem supportFun_smul_of_nonneg {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) {k : ℝ} (hk : 0 ≤ k)
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (k • A) c = k * supportFun A c :=
  Convex.supportFun_smul_set_of_nonneg hAne hAbdd hk c

/-- **Proposition 1 (Scaling, cost)**: $\mu_{k\mathcal{A}}(c) = k\mu_{\mathcal{A}}(c)$
for $k \ge 0$. -/
theorem costFun_smul_of_nonneg {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) {k : ℝ} (hk : 0 ≤ k)
    (c : EuclideanSpace ℝ (Fin n)) :
    costFun (k • A) c = k * costFun A c :=
  Convex.costFun_smul_of_nonneg hAne hAbdd hk c

/-- **Proposition 1 (Linear Transformation, support)**:
$\sigma_{R\mathcal{A}}(c) = \sigma_{\mathcal{A}}(R^T c)$. -/
theorem supportFun_image_toEuclideanLin {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin m)) :
    supportFun (Matrix.toEuclideanLin R '' A) c = supportFun A (Matrix.toEuclideanLin Rᵀ c) :=
  (Convex.supportFun_image_linearMap (Matrix.toEuclideanLin R) A c).trans
    (congrArg (Convex.supportFun A) (DFunLike.congr_fun (adjoint_toEuclideanLin_real R) c))

/-- **Proposition 1 (Linear Transformation, cost)**:
$\mu_{R\mathcal{A}}(c) = \mu_{\mathcal{A}}(R^T c)$. -/
theorem costFun_image_toEuclideanLin {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin m)) :
    costFun (Matrix.toEuclideanLin R '' A) c = costFun A (Matrix.toEuclideanLin Rᵀ c) :=
  (Convex.costFun_image_linearMap (Matrix.toEuclideanLin R) A c).trans
    (congrArg (Convex.costFun A) (DFunLike.congr_fun (adjoint_toEuclideanLin_real R) c))

/-- Minkowski sum identity for `supportFun` under directional upper boundedness. -/
theorem supportFun_add_of_bddAbove {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hAne : A.Nonempty)
    (hAbdd : BddAbove ((fun x ↦ inner ℝ c x) '' A)) (hBne : B.Nonempty)
    (hBbdd : BddAbove ((fun x ↦ inner ℝ c x) '' B)) :
    supportFun (A + B) c = supportFun A c + supportFun B c :=
  Convex.supportFun_add_of_bddAbove hAne (bddAbove_inner_swap hAbdd) hBne
    (bddAbove_inner_swap hBbdd)

/-- Minkowski sum identity for `costFun` under directional lower boundedness. -/
theorem costFun_add_of_bddBelow {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hAne : A.Nonempty)
    (hAbdd : BddBelow ((fun x ↦ inner ℝ c x) '' A)) (hBne : B.Nonempty)
    (hBbdd : BddBelow ((fun x ↦ inner ℝ c x) '' B)) :
    costFun (A + B) c = costFun A c + costFun B c :=
  Convex.costFun_add_of_bddBelow hAne hAbdd hBne hBbdd

/-- Translation identity for `supportFun` under directional upper boundedness. -/
theorem supportFun_add_singleton_of_bddAbove {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hAne : A.Nonempty)
    (hAbdd : BddAbove ((fun x ↦ inner ℝ c x) '' A)) (v : EuclideanSpace ℝ (Fin n)) :
    supportFun (A + {v}) c = supportFun A c + inner ℝ c v :=
  (Convex.supportFun_add_singleton_of_bddAbove hAne (bddAbove_inner_swap hAbdd) v).trans
    (by rw [real_inner_comm])

/-- Translation identity for `costFun` under directional lower boundedness. -/
theorem costFun_add_singleton_of_bddBelow {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hAne : A.Nonempty)
    (hAbdd : BddBelow ((fun x ↦ inner ℝ c x) '' A)) (v : EuclideanSpace ℝ (Fin n)) :
    costFun (A + {v}) c = costFun A c + inner ℝ c v :=
  Convex.costFun_add_singleton_of_bddBelow hAne hAbdd v

/-- **Proposition 1 (Translation, support)**:
$\sigma_{\mathcal{A} + v}(c) = \sigma_{\mathcal{A}}(c) + c^T v$. -/
theorem supportFun_add_singleton {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (v c : EuclideanSpace ℝ (Fin n)) :
    supportFun (A + {v}) c = supportFun A c + inner ℝ c v :=
  (Convex.supportFun_add_singleton hAne hAbdd v c).trans (by rw [real_inner_comm])

/-- **Proposition 1 (Translation, cost)**:
$\mu_{\mathcal{A} + v}(c) = \mu_{\mathcal{A}}(c) + c^T v$. -/
theorem costFun_add_singleton {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (v c : EuclideanSpace ℝ (Fin n)) :
    costFun (A + {v}) c = costFun A c + inner ℝ c v :=
  Convex.costFun_add_singleton hAne hAbdd v c

/-- **Proposition 1 (Minkowski Sum, support)**:
$\sigma_{\mathcal{A} \oplus \mathcal{B}}(c) = \sigma_{\mathcal{A}}(c) + \sigma_{\mathcal{B}}(c)$. -/
theorem supportFun_add {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B)
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (A + B) c = supportFun A c + supportFun B c :=
  Convex.supportFun_add hAne hAbdd hBne hBbdd c

/-- **Proposition 1 (Minkowski Sum, cost)**:
$\mu_{\mathcal{A} \oplus \mathcal{B}}(c) = \mu_{\mathcal{A}}(c) + \mu_{\mathcal{B}}(c)$. -/
theorem costFun_add {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B)
    (c : EuclideanSpace ℝ (Fin n)) :
    costFun (A + B) c = costFun A c + costFun B c :=
  Convex.costFun_add hAne hAbdd hBne hBbdd c

/-- The support function of `convexHull ℝ S` equals the support function of `S`. -/
theorem supportFun_convexHull {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (convexHull ℝ S) c = supportFun S c :=
  Convex.supportFun_convexHull hSne hSbdd c

/-- The cost function of `convexHull ℝ S` equals the cost function of `S`. -/
theorem costFun_convexHull {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin n)) :
    costFun (convexHull ℝ S) c = costFun S c :=
  Convex.costFun_convexHull hSne hSbdd c

/-- **Proposition 1 (Convex Hull, binary support)**:
$\sigma_{\mathrm{co}(\{\mathcal{A}, \mathcal{B}\})}(c) =
\sup\{\sigma_{\mathcal{A}}(c), \sigma_{\mathcal{B}}(c)\}$. -/
theorem supportFun_convexHull_union {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B)
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (convexHull ℝ (A ∪ B)) c = max (supportFun A c) (supportFun B c) :=
  Convex.supportFun_convexHull_union hAne hAbdd hBne hBbdd c

/-- **Proposition 1 (Convex Hull, binary cost)**:
$\mu_{\mathrm{co}(\{\mathcal{A}, \mathcal{B}\})}(c) =
\inf\{\mu_{\mathcal{A}}(c), \mu_{\mathcal{B}}(c)\}$. -/
theorem costFun_convexHull_union {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B)
    (c : EuclideanSpace ℝ (Fin n)) :
    costFun (convexHull ℝ (A ∪ B)) c = min (costFun A c) (costFun B c) :=
  Convex.costFun_convexHull_union hAne hAbdd hBne hBbdd c

/-- Finite-indexed convex hull support function identity:
$\sigma_{\mathrm{co}(\bigcup_i \mathcal{A}^{(i)})}(c) = \sup_i \sigma_{\mathcal{A}^{(i)}}(c)$. -/
theorem supportFun_convexHull_iUnion {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Set (EuclideanSpace ℝ (Fin n))} (hAne : ∀ i, (A i).Nonempty)
    (hAbdd : ∀ i, Bornology.IsBounded (A i)) (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (convexHull ℝ (⋃ i, A i)) c =
      Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ supportFun (A i) c :=
  (Convex.supportFun_convexHull_iUnion hAne hAbdd c).trans
    (by rw [Finset.sup'_eq_csSup_image]; simp)

/-- Finite-indexed convex hull cost function identity:
$\mu_{\mathrm{co}(\bigcup_i \mathcal{A}^{(i)})}(c) = \inf_i \mu_{\mathcal{A}^{(i)}}(c)$. -/
theorem costFun_convexHull_iUnion {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Set (EuclideanSpace ℝ (Fin n))} (hAne : ∀ i, (A i).Nonempty)
    (hAbdd : ∀ i, Bornology.IsBounded (A i)) (c : EuclideanSpace ℝ (Fin n)) :
    costFun (convexHull ℝ (⋃ i, A i)) c =
      Finset.inf' Finset.univ Finset.univ_nonempty fun i ↦ costFun (A i) c :=
  (Convex.costFun_convexHull_iUnion hAne hAbdd c).trans
    (by rw [Finset.inf'_eq_csInf_image]; simp)

end SupportCostCalculus

/-! ### 3. Signed distance, halfspaces, subset antitonicity, and lower bound -/

section SignedDistance

variable {n : ℕ}

/-- Minimum translational distance between two subsets $\mathcal{V}, \mathcal{O} \subseteq
\mathbb{R}^n$: $\mathrm{dist}(\mathcal{V}, \mathcal{O}) =
\inf \{ \|v\| \mid (\mathcal{V} + v) \cap \mathcal{O} \neq \emptyset \}$. -/
public abbrev setDist {n : ℕ} := Convex.setDist (E := EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `setDist`. -/
theorem setDist_def (V O : Set (EuclideanSpace ℝ (Fin n))) :
    setDist V O =
      sInf {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), r = ‖v‖ ∧ ((V + {v}) ∩ O).Nonempty} := by
  refine (Convex.setDist_def V O).trans ?_
  congr 1; ext r
  simp only [mem_image, Prod.exists, mem_prod, mem_ofPred_eq]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, hr⟩ ↦ ⟨y - x, hr ▸ norm_sub_rev x y,
    ⟨y, ⟨x, hx, y - x, mem_singleton _, add_sub_cancel x y⟩, hy⟩⟩,
    fun ⟨v, hr, ⟨y, ⟨x, hx, w, hw, hxw⟩, hy⟩⟩ ↦ ⟨x, y, ⟨hx, hy⟩, by
      rw [mem_singleton_iff] at hw; subst hw; rw [hr, ← hxw, sub_add_cancel_left, norm_neg]⟩⟩

/-- Topological identity $\mathcal{O} \setminus \partial\mathcal{O} = \mathrm{int}(\mathcal{O})$
matching the paper's penetration-depth definition. -/
theorem diff_frontier_eq_interior (O : Set (EuclideanSpace ℝ (Fin n))) :
    O \ frontier O = interior O :=
  Convex.diff_frontier_eq_interior O

/-- Penetration depth between $\mathcal{V}, \mathcal{O} \subseteq \mathbb{R}^n$ (Eq. 2):
$\mathrm{pen}(\mathcal{V}, \mathcal{O}) =
\inf \{ \|v\| \mid (\mathcal{V} + v) \cap \mathrm{int}(\mathcal{O}) = \emptyset \}$. -/
def penetrationDepth (V O : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), r = ‖v‖ ∧ Disjoint (V + {v}) (interior O)}

/-- Definitional unfolding of `penetrationDepth`. -/
theorem penetrationDepth_def (V O : Set (EuclideanSpace ℝ (Fin n))) :
    penetrationDepth V O =
      sInf {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), r = ‖v‖ ∧ Disjoint (V + {v}) (interior O)} :=
  rfl

/-- Signed distance $\mathrm{sd}(\mathcal{V}, \mathcal{O}) =
\mathrm{dist}(\mathcal{V}, \mathcal{O}) - \mathrm{pen}(\mathcal{V}, \mathcal{O})$ (Eq. 3). -/
def signedDist (V O : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  setDist V O - penetrationDepth V O

/-- Definitional unfolding of `signedDist`. -/
theorem signedDist_def (V O : Set (EuclideanSpace ℝ (Fin n))) :
    signedDist V O = setDist V O - penetrationDepth V O :=
  rfl

/-- `setDist` is always nonnegative. -/
theorem setDist_nonneg (V O : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ setDist V O :=
  Convex.setDist_nonneg V O

/-- `penetrationDepth` is always nonnegative. -/
theorem penetrationDepth_nonneg (V O : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ penetrationDepth V O :=
  Real.sInf_nonneg fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _

/-- If `V` and `O` intersect, then `setDist V O = 0`. -/
theorem setDist_eq_zero_of_inter_nonempty {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hVO : (V ∩ O).Nonempty) : setDist V O = 0 :=
  Convex.setDist_eq_zero_of_inter_nonempty hVO

/-- If `V` and `interior O` are disjoint, then `penetrationDepth V O = 0`. -/
theorem penetrationDepth_eq_zero_of_disjoint_interior {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hVO : Disjoint V (interior O)) : penetrationDepth V O = 0 := by
  refine le_antisymm ?_ (penetrationDepth_nonneg V O)
  refine csInf_le ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ ?_
  exact ⟨0, norm_zero.symm, by simpa using hVO⟩

/-- If `V` and `O` are disjoint, then `penetrationDepth V O = 0`. -/
theorem penetrationDepth_eq_zero_of_disjoint {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hVO : Disjoint V O) : penetrationDepth V O = 0 :=
  penetrationDepth_eq_zero_of_disjoint_interior (hVO.mono_right interior_subset)

private lemma disjoint_add_interior_of_notMem_interior_sub
    {V O : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∉ interior (O - V)) :
    Disjoint (V + {v}) (interior O) := by
  have hsub : interior O - V ⊆ interior (O - V) :=
    interior_maximal (sub_subset_sub interior_subset Subset.rfl) isOpen_interior.sub_right
  refine disjoint_left.mpr fun y hyV hyO ↦ ?_
  rcases hyV with ⟨x, hx, w, hw, rfl⟩
  rw [mem_singleton_iff] at hw
  subst w
  exact hv (hsub ⟨x + v, hyO, x, hx, add_sub_cancel_left x v⟩)

private lemma notMem_interior_sub_of_disjoint_add_interior
    {V O : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hVne : V.Nonempty) (hVconv : Convex ℝ V)
    (hOconv : Convex ℝ O) (hOint : (interior O).Nonempty)
    (hdisj : Disjoint (V + {v}) (interior O)) :
    v ∉ interior (O - V) := by
  obtain ⟨f, u, hfO, hfV⟩ := geometric_hahn_banach_open hOconv.interior isOpen_interior
    (hVconv.add (convex_singleton v)) hdisj.symm
  have hO_sub : O ⊆ closure (interior O) := by
    rw [hOconv.closure_interior_eq_closure_of_nonempty_interior hOint]
    exact subset_closure
  have hO_le : ∀ y ∈ O, f y ≤ u := fun y hy ↦
    (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
      (fun z hz ↦ (hfO z hz).le) (hO_sub hy)
  have hsub_le : ∀ w ∈ O - V, f w ≤ f v := by
    rintro _ ⟨y, hyO, x, hxV, rfl⟩
    have hxv : u ≤ f (x + v) := hfV (x + v) ⟨x, hxV, v, mem_singleton v, rfl⟩
    have hy : f y ≤ u := hO_le y hyO
    rw [map_add] at hxv
    rw [map_sub]
    linarith
  obtain ⟨x₀, hx₀⟩ := hVne
  obtain ⟨y₀, hy₀⟩ := hOint
  let d : EuclideanSpace ℝ (Fin n) := x₀ + v - y₀
  have hfd : 0 < f d := by
    have hxv : u ≤ f (x₀ + v) := hfV (x₀ + v) ⟨x₀, hx₀, v, mem_singleton v, rfl⟩
    have hy : f y₀ < u := hfO y₀ hy₀
    change 0 < f (x₀ + v - y₀)
    rw [map_sub]
    linarith
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, map_zero] at hfd
    exact lt_irrefl 0 hfd
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  intro hv_int
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
  let t : ℝ := ε / (2 * ‖d‖)
  have ht_pos : 0 < t := by positivity
  have hmem : v + t • d ∈ O - V := interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hcalc : t * ‖d‖ = ε / 2 := by
      dsimp only [t]
      field_simp [hd_pos.ne']
    linarith
  have hle := hsub_le (v + t • d) hmem
  rw [map_add, map_smul, smul_eq_mul] at hle
  nlinarith

/-- The literal penetration depth is bounded above by the Minkowski-difference penetration depth
`Convex.penetrationDepth` whenever `O - V ≠ Set.univ`. -/
theorem penetrationDepth_le_convexPenetrationDepth {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hOV : O - V ≠ Set.univ) :
    penetrationDepth V O ≤ Convex.penetrationDepth V O := by
  rw [penetrationDepth_def, Convex.penetrationDepth_def]
  have hne : ((‖·‖) '' (interior (O - V))ᶜ).Nonempty := by
    obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hOV
    exact ⟨‖v‖, v, fun h ↦ hv (interior_subset h), rfl⟩
  refine csInf_le_csInf ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ hne ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, rfl, disjoint_add_interior_of_notMem_interior_sub hv⟩

/-- The Minkowski-difference signed distance `Convex.signedDist` is bounded above by the literal
signed distance `signedDist` whenever `O - V ≠ Set.univ`. -/
theorem convexSignedDist_le_signedDist {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hOV : O - V ≠ Set.univ) :
    Convex.signedDist V O ≤ signedDist V O := by
  rw [Convex.signedDist_def, signedDist_def]
  exact sub_le_sub_left (penetrationDepth_le_convexPenetrationDepth hOV) (setDist V O)

/-- Under convex regularity (`(interior O).Nonempty ∨ Disjoint V O`), the literal penetration depth
coincides with `Convex.penetrationDepth`. -/
theorem penetrationDepth_eq_convexPenetrationDepth {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hVne : V.Nonempty) (hVconv : Convex ℝ V) (hOconv : Convex ℝ O)
    (hreg : (interior O).Nonempty ∨ Disjoint V O) :
    penetrationDepth V O = Convex.penetrationDepth V O := by
  rcases hreg with hOint | hdisj
  · rw [penetrationDepth_def, Convex.penetrationDepth_def]
    congr 1
    ext r
    simp only [mem_image, mem_compl_iff, mem_ofPred_eq]
    exact ⟨fun ⟨v, hr, hdisj⟩ ↦
      ⟨v, notMem_interior_sub_of_disjoint_add_interior hVne hVconv hOconv hOint hdisj, hr.symm⟩,
      fun ⟨v, hv, hr⟩ ↦ ⟨v, hr.symm, disjoint_add_interior_of_notMem_interior_sub hv⟩⟩
  · rw [penetrationDepth_eq_zero_of_disjoint hdisj,
      Convex.penetrationDepth_eq_zero_of_disjoint hdisj]

/-- Under convex regularity (`(interior O).Nonempty ∨ Disjoint V O`), the literal signed distance
coincides with `Convex.signedDist`. -/
theorem signedDist_eq_convexSignedDist {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hVne : V.Nonempty) (hVconv : Convex ℝ V) (hOconv : Convex ℝ O)
    (hreg : (interior O).Nonempty ∨ Disjoint V O) :
    signedDist V O = Convex.signedDist V O := by
  rw [signedDist_def, Convex.signedDist_def,
    penetrationDepth_eq_convexPenetrationDepth hVne hVconv hOconv hreg]

/-- Closed upper halfspace $\mathcal{H}^+ = \{ x \in \mathbb{R}^n \mid c^T x \ge \alpha \}$. -/
public abbrev halfspaceGe {n : ℕ} := Convex.halfspaceGe (E := EuclideanSpace ℝ (Fin n))

/-- Closed lower halfspace $\mathcal{H}^- = \{ x \in \mathbb{R}^n \mid c^T x \le \beta \}$. -/
public abbrev halfspaceLe {n : ℕ} := Convex.halfspaceLe (E := EuclideanSpace ℝ (Fin n))

/-- Characterization of the interior of `halfspaceLe c β` for unit vector `c`. -/
theorem interior_halfspaceLe {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = 1) (β : ℝ) :
    interior (halfspaceLe c β) = {x | inner ℝ c x < β} :=
  Convex.interior_halfspaceLe (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)) β

private lemma setDist_halfspaceGe_halfspaceLe {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = 1)
    (α β : ℝ) :
    setDist (halfspaceGe c α) (halfspaceLe c β) = max (α - β) 0 := by
  by_cases h : α ≤ β
  · rw [max_eq_right (sub_nonpos.mpr h)]
    refine setDist_eq_zero_of_inter_nonempty ⟨α • c, ?_, ?_⟩
    · simp [Convex.mem_halfspaceGe, inner_smul_right, hc]
    · simp [Convex.mem_halfspaceLe, inner_smul_right, hc, h]
  · push Not at h
    rw [max_eq_left (sub_pos.mpr h).le, setDist_def]
    have hmem : α - β ∈ {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        r = ‖v‖ ∧ ((halfspaceGe c α + {v}) ∩ halfspaceLe c β).Nonempty} := by
      refine ⟨(β - α) • c, ?_, β • c, ?_, ?_⟩
      · rw [norm_smul, hc, mul_one, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr h), neg_sub]
      · refine ⟨α • c, ?_, (β - α) • c, mem_singleton _, ?_⟩
        · simp [Convex.mem_halfspaceGe, inner_smul_right, hc]
        · dsimp only
          rw [← add_smul, add_sub_cancel]
      · simp [Convex.mem_halfspaceLe, inner_smul_right, hc]
    refine le_antisymm
      (csInf_le ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ hmem)
      (le_csInf ⟨_, hmem⟩ ?_)
    rintro r ⟨v, rfl, y, ⟨x, hx, w, hw, hxw⟩, hy⟩
    rw [mem_singleton_iff] at hw
    subst w
    rw [Convex.mem_halfspaceGe] at hx
    rw [Convex.mem_halfspaceLe, ← hxw, inner_add_right] at hy
    have hcs : inner ℝ c (-v) ≤ ‖v‖ := by
      simpa [hc] using real_inner_le_norm c (-v)
    rw [inner_neg_right] at hcs
    linarith

private lemma penetrationDepth_halfspaceGe_halfspaceLe {c : EuclideanSpace ℝ (Fin n)}
    (hc : ‖c‖ = 1) (α β : ℝ) :
    penetrationDepth (halfspaceGe c α) (halfspaceLe c β) = max (β - α) 0 := by
  have hcc : inner ℝ c c = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  by_cases h : β ≤ α
  · rw [max_eq_right (sub_nonpos.mpr h)]
    refine penetrationDepth_eq_zero_of_disjoint_interior (disjoint_left.mpr fun x hxGe hxInt ↦ ?_)
    rw [Convex.mem_halfspaceGe] at hxGe
    rw [interior_halfspaceLe hc, mem_ofPred_eq] at hxInt
    linarith
  · push Not at h
    rw [max_eq_left (sub_pos.mpr h).le, penetrationDepth_def]
    have hmem : β - α ∈ {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        r = ‖v‖ ∧ Disjoint (halfspaceGe c α + {v}) (interior (halfspaceLe c β))} := by
      refine ⟨(β - α) • c, ?_, disjoint_left.mpr fun y hyGe hyInt ↦ ?_⟩
      · rw [norm_smul, hc, mul_one, Real.norm_of_nonneg (sub_pos.mpr h).le]
      · rcases hyGe with ⟨x, hx, w, hw, rfl⟩
        rw [mem_singleton_iff] at hw
        subst w
        rw [Convex.mem_halfspaceGe] at hx
        rw [interior_halfspaceLe hc, mem_ofPred_eq, inner_add_right, inner_smul_right, hcc,
          mul_one] at hyInt
        linarith
    refine le_antisymm
      (csInf_le ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ hmem)
      (le_csInf ⟨_, hmem⟩ ?_)
    rintro r ⟨v, rfl, hdisj⟩
    have hx : α • c ∈ halfspaceGe c α := by
      simp [Convex.mem_halfspaceGe, inner_smul_right, hc]
    have hnot : α • c + v ∉ interior (halfspaceLe c β) :=
      disjoint_left.mp hdisj ⟨α • c, hx, v, mem_singleton v, rfl⟩
    rw [interior_halfspaceLe hc, mem_ofPred_eq, not_lt, inner_add_right, inner_smul_right, hcc,
      mul_one] at hnot
    have hcs : inner ℝ c v ≤ ‖v‖ := by simpa [hc] using real_inner_le_norm c v
    linarith

/-- **Lemma 1**: For unit vector $c \in \mathbb{R}^n$ ($\|c\| = 1$)
and halfspaces $\mathcal{H}^+ = \{x \mid c^T x \ge \alpha\}$ and
$\mathcal{H}^- = \{x \mid c^T x \le \beta\}$, $\mathrm{sd}(\mathcal{H}^+, \mathcal{H}^-) =
\alpha - \beta$. -/
theorem signedDist_halfspaceGe_halfspaceLe {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = 1)
    (α β : ℝ) :
    signedDist (halfspaceGe c α) (halfspaceLe c β) = α - β := by
  rw [signedDist_def, setDist_halfspaceGe_halfspaceLe hc,
    penetrationDepth_halfspaceGe_halfspaceLe hc]
  rcases le_total α β with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- **Lemma 2 (`\label{lem:sd_subset}`, separation form)**: Subset antitonicity of signed distance
whenever $\mathcal{C}^+$ can be translated away from $\mathrm{int}(\mathcal{D}^+)$. -/
theorem signedDist_antitone_of_disjoint {C C' D D' : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hDne : D.Nonempty) (hCC' : C ⊆ C') (hDD' : D ⊆ D')
    (hsep : ∃ v : EuclideanSpace ℝ (Fin n), Disjoint (C' + {v}) (interior D')) :
    signedDist C' D' ≤ signedDist C D := by
  rw [signedDist_def, signedDist_def]
  have hdist : setDist C' D' ≤ setDist C D := by
    rw [setDist_def, setDist_def]
    obtain ⟨x₀, hx₀⟩ := hCne
    obtain ⟨y₀, hy₀⟩ := hDne
    have hne : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        r = ‖v‖ ∧ ((C + {v}) ∩ D).Nonempty}.Nonempty :=
      ⟨‖y₀ - x₀‖, y₀ - x₀, rfl, y₀, ⟨x₀, hx₀, y₀ - x₀, mem_singleton _, add_sub_cancel x₀ y₀⟩,
        hy₀⟩
    refine csInf_le_csInf ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ hne ?_
    rintro r ⟨v, rfl, y, hyC, hyD⟩
    exact ⟨v, rfl, y, add_subset_add_right hCC' hyC, hDD' hyD⟩
  have hpen : penetrationDepth C D ≤ penetrationDepth C' D' := by
    rw [penetrationDepth_def, penetrationDepth_def]
    obtain ⟨v₀, hv₀⟩ := hsep
    have hne : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        r = ‖v‖ ∧ Disjoint (C' + {v}) (interior D')}.Nonempty :=
      ⟨‖v₀‖, v₀, rfl, hv₀⟩
    refine csInf_le_csInf ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ hne ?_
    rintro r ⟨v, rfl, hdisj⟩
    exact ⟨v, rfl, hdisj.mono (add_subset_add_right hCC') (interior_mono hDD')⟩
  linarith

/-- **Lemma 2**: Subset antitonicity of signed distance: if
$\mathcal{C} \subseteq \mathcal{C}^+$ and $\mathcal{D} \subseteq \mathcal{D}^+$ with
$\mathcal{C}, \mathcal{D}$ nonempty and $\mathcal{D}^+ - \mathcal{C}^+ \neq \mathbb{R}^n$, then
$\mathrm{sd}(\mathcal{C}, \mathcal{D}) \ge \mathrm{sd}(\mathcal{C}^+, \mathcal{D}^+)$. -/
theorem signedDist_antitone {C C' D D' : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hDne : D.Nonempty) (hCC' : C ⊆ C') (hDD' : D ⊆ D')
    (hD'C' : D' - C' ≠ Set.univ) :
    signedDist C' D' ≤ signedDist C D := by
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hD'C'
  exact signedDist_antitone_of_disjoint hCne hDne hCC' hDD'
    ⟨v, disjoint_add_interior_of_notMem_interior_sub fun h ↦ hv (interior_subset h)⟩

/-- Directional-boundedness form of **Lemma 4**:
for nonempty sets $\mathcal{C}, \mathcal{D} \subseteq \mathbb{R}^n$ and unit vector $c$
with $\mathcal{C}$ bounded below and $\mathcal{D}$ bounded above in direction $c$,
$\mu_{\mathcal{C}}(c) - \sigma_{\mathcal{D}}(c) \le \mathrm{sd}(\mathcal{C}, \mathcal{D})$. -/
theorem costFun_sub_supportFun_le_signedDist_of_bdd {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hDne : D.Nonempty) {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = 1)
    (hC_bdd : BddBelow ((fun x ↦ inner ℝ c x) '' C))
    (hD_bdd : BddAbove ((fun x ↦ inner ℝ c x) '' D)) :
    costFun C c - supportFun D c ≤ signedDist C D := by
  have hCsub : C ⊆ halfspaceGe c (costFun C c) := fun x hx ↦
    (Convex.mem_halfspaceGe).mpr (costFun_le_inner_of_bddBelow hC_bdd hx)
  have hDsub : D ⊆ halfspaceLe c (supportFun D c) := fun y hy ↦
    (Convex.mem_halfspaceLe).mpr (inner_le_supportFun_of_bddAbove hD_bdd hy)
  have hcc : inner ℝ c c = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hsep : ∃ v : EuclideanSpace ℝ (Fin n),
      Disjoint (halfspaceGe c (costFun C c) + {v}) (interior (halfspaceLe c (supportFun D c))) := by
    refine ⟨(supportFun D c - costFun C c) • c, disjoint_left.mpr fun y hyGe hyInt ↦ ?_⟩
    rcases hyGe with ⟨x, hx, w, hw, rfl⟩
    rw [mem_singleton_iff] at hw
    subst w
    rw [Convex.mem_halfspaceGe] at hx
    rw [interior_halfspaceLe hc, mem_ofPred_eq, inner_add_right, inner_smul_right, hcc,
      mul_one] at hyInt
    linarith
  calc
    costFun C c - supportFun D c
        = signedDist (halfspaceGe c (costFun C c)) (halfspaceLe c (supportFun D c)) :=
      (signedDist_halfspaceGe_halfspaceLe hc (costFun C c) (supportFun D c)).symm
    _ ≤ signedDist C D :=
      signedDist_antitone_of_disjoint hCne hDne hCsub hDsub hsep

/-- **Lemma 4**: For nonempty bounded sets
$\mathcal{C}, \mathcal{D} \subseteq \mathbb{R}^n$ and any unit vector $c \in \mathbb{R}^n$
($\|c\| = 1$), $\mathrm{sd}(\mathcal{C}, \mathcal{D}) \ge \mu_{\mathcal{C}}(c) -
\sigma_{\mathcal{D}}(c)$. -/
theorem costFun_sub_supportFun_le_signedDist {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C)
    (hDne : D.Nonempty) (hDbdd : Bornology.IsBounded D)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = 1) :
    costFun C c - supportFun D c ≤ signedDist C D :=
  costFun_sub_supportFun_le_signedDist_of_bdd hCne hDne hc
    (bddBelow_inner_image hCbdd c) (bddAbove_inner_image hDbdd c)

end SignedDistance

end Papers.arxiv_2302_09704
