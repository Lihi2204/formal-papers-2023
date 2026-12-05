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

public import Papers.arxiv_2302_09704.SignedDistSeparation
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Differentiable Signed Distance Conditions for Discrete Collision Avoidance

This module formalizes the discrete collision avoidance representations of James Guthrie,
"A Differentiable Signed Distance Representation for Continuous Collision Avoidance in
Optimization-Based Motion Planning" (`arXiv:2302.09704v1`, Section III and Section IV-A–IV-B):

- Rigid-body pose geometry `poseSet R A p` ($R \mathcal{A} + p$), preservation of nonempty
  interiors, closedness, and properness under orthogonal matrices, and cost-minus-support
  expansion (`costFun_poseSet_sub_supportFun_poseSet_of_bdd`,
  `costFun_poseSet_sub_supportFun_poseSet`, Eq. 19).
- Necessary and sufficient unit-certificate conditions for compact
  (`le_signedDist_poseSet_iff_exists_unit`) and closed
  (`le_signedDist_poseSet_iff_exists_unit_of_isClosed`) obstacles, plus the $\gamma > 0$ explicit
  inverse-norm bound and convex norm-ball relaxation (`inv_norm_mul_le_signedDist_poseSet`,
  `le_signedDist_poseSet_of_exists_norm_le_one`, `lt_signedDist_poseSet_of_exists_norm_lt_one`,
  `le_signedDist_poseSet_iff_exists_norm_le_one`, Remark 1).
- Multi-component convex-hull signed distance (`\label{smooth_sd_2}`,
  `le_signedDist_poseSet_convexHull_iUnion_iff`) and its $n_{\mathcal{A}} = n_{\mathcal{B}} = 1$
  reduction (`le_signedDist_poseSet_convexHull_iUnion_one_iff`, Remark 2).
- Polyhedral (`le_signedDist_polytope_iff`) and ellipsoidal (`ellipsoidSet` via canonical
  `Matrix.quadraticEllipsoid 0`, `supportFun_ellipsoidSet`, `costFun_ellipsoidSet`,
  `le_signedDist_ellipsoid_iff`, `le_signedDist_ellipsoid_iff_of_mem_specialOrthogonalGroup`,
  `lt_signedDist_ellipsoid_of_smoothed`) specializations (Section IV-B).
- Unconditional non-degenerate $\mathbb{R}^2$ joint-hypothesis witnesses (`witness_lemma6_r2`,
  `witness_theorem1_r2`, `witness_ellipsoid_r2`).

## Formalization notes

See `Papers/arxiv_2302_09704/README.md` (`## Formalization Notes`) for formalization notes
covering this paper.
-/

@[expose] public section

namespace Papers.arxiv_2302_09704

open Set Metric
open scoped Matrix Pointwise RealInnerProductSpace

/-! ### 1. Rigid-body pose geometry and cost-minus-support expansion -/

section PoseGeometry

/-- Rigid-body pose set $R \mathcal{S} + p = \{ R x + p \mid x \in \mathcal{S} \} \subseteq
\mathbb{R}^m$. -/
noncomputable def poseSet {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  (Matrix.toEuclideanLin R '' S) + {p}

/-- Definitional unfolding of `poseSet`. -/
theorem poseSet_def {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin m)) :
    poseSet R S p = (Matrix.toEuclideanLin R '' S) + {p} := rfl

/-- Membership characterization of `poseSet R S p`. -/
@[simp, grind =]
theorem mem_poseSet_iff {m n : ℕ} {R : Matrix (Fin m) (Fin n) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {p y : EuclideanSpace ℝ (Fin m)} :
    y ∈ poseSet R S p ↔ ∃ x ∈ S, Matrix.toEuclideanLin R x + p = y := by
  simp only [poseSet_def, mem_add, mem_image, mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, w, hw, hxy⟩ ↦ ⟨x, hx, hw ▸ hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨Matrix.toEuclideanLin R x, ⟨x, hx, rfl⟩, p, rfl, hxy⟩⟩

/-- Nonemptiness of `poseSet R S p` when `S` is nonempty. -/
theorem nonempty_poseSet {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty) (p : EuclideanSpace ℝ (Fin m)) :
    (poseSet R S p).Nonempty := (hSne.image _).add (singleton_nonempty p)

/-- Compactness of `poseSet R S p` when `S` is compact. -/
theorem isCompact_poseSet {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hScpt : IsCompact S) (p : EuclideanSpace ℝ (Fin m)) :
    IsCompact (poseSet R S p) :=
  (hScpt.image (Matrix.toEuclideanLin R).continuous_of_finiteDimensional).add isCompact_singleton

/-- Boundedness of `poseSet R S p` when `S` is bounded. -/
theorem isBounded_poseSet {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSbdd : Bornology.IsBounded S)
    (p : EuclideanSpace ℝ (Fin m)) : Bornology.IsBounded (poseSet R S p) :=
  ((Matrix.toEuclideanLin R).toContinuousLinearMap.lipschitzWith.isBounded_image hSbdd).add
    Bornology.isBounded_singleton

/-- Convexity of `poseSet R S p` when `S` is convex. -/
theorem convex_poseSet {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSconv : Convex ℝ S) (p : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (poseSet R S p) :=
  (hSconv.linear_image (Matrix.toEuclideanLin R)).add (convex_singleton p)

private noncomputable def poseHomeomorph {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun x := Matrix.toEuclideanLin S x + d
  invFun y := Matrix.toEuclideanLin Sᵀ (y - d)
  left_inv x := by
    have h1 : star S * S = 1 := congrArg Subtype.val (Unitary.star_mul_self ⟨S, hS⟩)
    have hS'S : Sᵀ * S = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    dsimp only
    rw [add_sub_cancel_right, ← mul_toEuclideanLin_apply, hS'S, one_toEuclideanLin_apply]
  right_inv y := by
    have h1 : S * star S = 1 := congrArg Subtype.val (Unitary.mul_star_self ⟨S, hS⟩)
    have hSS : S * Sᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    dsimp only
    rw [map_sub, map_sub, ← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply, hSS,
      one_toEuclideanLin_apply, one_toEuclideanLin_apply, sub_add_cancel]
  continuous_toFun := (Matrix.toEuclideanLin S).continuous_of_finiteDimensional.add continuous_const
  continuous_invFun := (Matrix.toEuclideanLin Sᵀ).continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)

private lemma poseHomeomorph_image {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (d : EuclideanSpace ℝ (Fin n)) : poseHomeomorph hS d '' B = poseSet S B d := by
  ext y; simp only [mem_image, mem_poseSet_iff]; rfl

/-- Orthogonal matrices preserve nonempty interiors of subsets in `ℝⁿ`. -/
theorem nonempty_interior_poseSet_of_mem_orthogonalGroup {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBint : (interior B).Nonempty)
    (d : EuclideanSpace ℝ (Fin n)) : (interior (poseSet S B d)).Nonempty := by
  rw [← poseHomeomorph_image hS B d, ← (poseHomeomorph hS d).image_interior]; exact hBint.image _

/-- Orthogonal matrices preserve closedness of subsets in `ℝⁿ`. -/
theorem isClosed_poseSet_of_mem_orthogonalGroup {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBclosed : IsClosed B)
    (d : EuclideanSpace ℝ (Fin n)) : IsClosed (poseSet S B d) := by
  rw [← poseHomeomorph_image hS B d]; exact (poseHomeomorph hS d).isClosedMap B hBclosed

/-- Orthogonal matrices preserve properness (`≠ Set.univ`) of subsets in `ℝⁿ`. -/
theorem poseSet_ne_univ_of_mem_orthogonalGroup {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBne : B ≠ Set.univ)
    (d : EuclideanSpace ℝ (Fin n)) : poseSet S B d ≠ Set.univ := by
  rw [← poseHomeomorph_image hS B d]; intro huniv
  refine hBne (Set.eq_univ_of_univ_subset fun x _ ↦ ?_)
  obtain ⟨y, hy, hyx⟩ := huniv ▸ mem_univ (poseHomeomorph hS d x)
  exact (poseHomeomorph hS d).injective hyx ▸ hy

/-- Directional-boundedness form of **Equation (19)**:
$$\mu_{R\mathcal{A} + p}(c) - \sigma_{S\mathcal{B} + d}(c) =
\mu_{\mathcal{A}}(R^T c) - \sigma_{\mathcal{B}}(S^T c) + c^T (p - d).$$ -/
theorem costFun_poseSet_sub_supportFun_poseSet_of_bdd {m n : ℕ}
    (R S : Matrix (Fin m) (Fin n) ℝ) {A B : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin m)} (hAne : A.Nonempty)
    (hAbdd : BddBelow ((fun x ↦ inner ℝ (Matrix.toEuclideanLin Rᵀ c) x) '' A))
    (hBne : B.Nonempty)
    (hBbdd : BddAbove ((fun y ↦ inner ℝ (Matrix.toEuclideanLin Sᵀ c) y) '' B))
    (p d : EuclideanSpace ℝ (Fin m)) :
    costFun (poseSet R A p) c - supportFun (poseSet S B d) c =
      costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
        inner ℝ c (p - d) := by
  have hRA_bdd : BddBelow ((fun x ↦ inner ℝ c x) '' (Matrix.toEuclideanLin R '' A)) := by
    rw [← image_comp]; simpa only [Function.comp_def, inner_toEuclideanLin_left] using hAbdd
  have hSB_bdd : BddAbove ((fun y ↦ inner ℝ c y) '' (Matrix.toEuclideanLin S '' B)) := by
    rw [← image_comp]; simpa only [Function.comp_def, inner_toEuclideanLin_left] using hBbdd
  rw [poseSet_def, poseSet_def, costFun_add_singleton_of_bddBelow (hAne.image _) hRA_bdd p,
    supportFun_add_singleton_of_bddAbove (hBne.image _) hSB_bdd d,
    costFun_image_toEuclideanLin, supportFun_image_toEuclideanLin, inner_sub_right]
  ring

/-- **Equation (19)**: For nonempty bounded sets $\mathcal{A}, \mathcal{B} \subseteq \mathbb{R}^n$,
$$\mu_{R\mathcal{A} + p}(c) - \sigma_{S\mathcal{B} + d}(c) =
\mu_{\mathcal{A}}(R^T c) - \sigma_{\mathcal{B}}(S^T c) + c^T (p - d).$$ -/
theorem costFun_poseSet_sub_supportFun_poseSet {m n : ℕ}
    (R S : Matrix (Fin m) (Fin n) ℝ) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) (p d c : EuclideanSpace ℝ (Fin m)) :
    costFun (poseSet R A p) c - supportFun (poseSet S B d) c =
      costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
        inner ℝ c (p - d) :=
  costFun_poseSet_sub_supportFun_poseSet_of_bdd R S hAne
    (bddBelow_inner_image hAbdd _) hBne (bddAbove_inner_image hBbdd _) p d

end PoseGeometry

/-! ### 2. Lemma 6, convex norm relaxation, and Theorem 1 -/

section DiscreteAvoidance

/-- **Lemma 6 (`\label{smooth_sd_1}`, sufficiency)**: If there exists a unit vector
$c \in \mathbb{R}^n$ ($\|c\| = 1$) satisfying
$\gamma \le \mu_{\mathcal{A}}(R^T c) - \sigma_{\mathcal{B}}(S^T c) + c^T (p - d)$,
then $\mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d) \ge \gamma$. -/
theorem le_signedDist_poseSet_of_exists_unit {n : ℕ} {R S : Matrix (Fin n) (Fin n) ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) {p d : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hex : ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
      γ ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
        inner ℝ c (p - d)) :
    γ ≤ signedDist (poseSet R A p) (poseSet S B d) := by
  obtain ⟨c, hc, hle⟩ := hex
  rw [← costFun_poseSet_sub_supportFun_poseSet R S hAne hAbdd hBne hBbdd] at hle
  exact hle.trans (costFun_sub_supportFun_le_signedDist
    (nonempty_poseSet R hAne p) (isBounded_poseSet R hAbdd p)
    (nonempty_poseSet S hBne d) (isBounded_poseSet S hBbdd d) hc)

/-- **Lemma 6 (`\label{smooth_sd_1}`, equivalence)**: For nonempty compact convex sets
$\mathcal{A}, \mathcal{B} \subseteq \mathbb{R}^n$ ($n \ge 1$) with either
$\mathrm{int}(S\mathcal{B} + d) \neq \emptyset$ or $(R\mathcal{A} + p) \cap (S\mathcal{B} + d) =
\emptyset$, $\mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d) \ge \gamma$ if and only if there
exists $c \in \mathbb{R}^n$ with $\|c\| = 1$ and
$\gamma \le \mu_{\mathcal{A}}(R^T c) - \sigma_{\mathcal{B}}(S^T c) + c^T (p - d)$. -/
theorem le_signedDist_poseSet_iff_exists_unit {n : ℕ} [NeZero n] {R S : Matrix (Fin n) (Fin n) ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcpt : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hBcpt : IsCompact B) (hBne : B.Nonempty) (hBconv : Convex ℝ B)
    {p d : EuclideanSpace ℝ (Fin n)}
    (hreg : (interior (poseSet S B d)).Nonempty ∨ Disjoint (poseSet R A p) (poseSet S B d))
    (γ : ℝ) :
    γ ≤ signedDist (poseSet R A p) (poseSet S B d) ↔
      ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
        γ ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
          inner ℝ c (p - d) := by
  refine ⟨fun hγ ↦ ?_,
    le_signedDist_poseSet_of_exists_unit hAne hAcpt.isBounded hBne hBcpt.isBounded⟩
  obtain ⟨c, hc, heq⟩ := exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact
    (isCompact_poseSet R hAcpt p) (nonempty_poseSet R hAne p) (convex_poseSet R hAconv p)
    (isCompact_poseSet S hBcpt d) (nonempty_poseSet S hBne d) (convex_poseSet S hBconv d) hreg
  refine ⟨c, hc, ?_⟩
  rw [← costFun_poseSet_sub_supportFun_poseSet R S hAne hAcpt.isBounded hBne hBcpt.isBounded, ← heq]
  exact hγ

/-- **Lemma 6 (`\label{smooth_sd_1}`, closed-obstacle equivalence)**: For a nonempty compact
convex vehicle set $\mathcal{A} \subseteq \mathbb{R}^n$, a nonempty proper closed convex
obstacle set $\mathcal{B} \subseteq \mathbb{R}^n$ ($n \ge 1$), and $S \in O(n)$ with either
$\mathrm{int}(S\mathcal{B} + d) \neq \emptyset$ or
$(R\mathcal{A} + p) \cap (S\mathcal{B} + d) = \emptyset$,
$\mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d) \ge \gamma$ if and only if there exists
$c \in \mathbb{R}^n$ with $\|c\| = 1$, $\mathcal{B}$ bounded above in direction $S^T c$, and
$\gamma \le \mu_{\mathcal{A}}(R^T c) - \sigma_{\mathcal{B}}(S^T c) + c^T (p - d)$. -/
theorem le_signedDist_poseSet_iff_exists_unit_of_isClosed {n : ℕ} [NeZero n]
    {R S : Matrix (Fin n) (Fin n) ℝ} (hS_orth : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcpt : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hBclosed : IsClosed B) (hBne : B.Nonempty) (hBconv : Convex ℝ B) (hBne_univ : B ≠ Set.univ)
    {p d : EuclideanSpace ℝ (Fin n)}
    (hreg : (interior (poseSet S B d)).Nonempty ∨ Disjoint (poseSet R A p) (poseSet S B d))
    (γ : ℝ) :
    γ ≤ signedDist (poseSet R A p) (poseSet S B d) ↔
      ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
        BddAbove ((fun y ↦ inner ℝ (Matrix.toEuclideanLin Sᵀ c) y) '' B) ∧
        γ ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
          inner ℝ c (p - d) := by
  constructor
  · intro hγ
    obtain ⟨c, hc, _, hSB_bdd, heq⟩ := exists_unit_costFun_sub_supportFun_eq_signedDist
      (isCompact_poseSet R hAcpt p).isClosed (nonempty_poseSet R hAne p) (convex_poseSet R hAconv p)
      (ne_univ_of_isBounded (isBounded_poseSet R hAcpt.isBounded p))
      (isClosed_poseSet_of_mem_orthogonalGroup hS_orth hBclosed d) (nonempty_poseSet S hBne d)
      (convex_poseSet S hBconv d) (poseSet_ne_univ_of_mem_orthogonalGroup hS_orth hBne_univ d)
      (Or.inl (isBounded_poseSet R hAcpt.isBounded p)) hreg
    have hBbdd : BddAbove ((fun y ↦ inner ℝ (Matrix.toEuclideanLin Sᵀ c) y) '' B) := by
      obtain ⟨M, hM⟩ := hSB_bdd; refine ⟨M - inner ℝ c d, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hmem := hM ⟨Matrix.toEuclideanLin S y + d, mem_poseSet_iff.mpr ⟨y, hy, rfl⟩, rfl⟩
      dsimp only at hmem ⊢; rw [inner_add_right, inner_toEuclideanLin_left] at hmem; linarith
    refine ⟨c, hc, hBbdd, ?_⟩
    rw [← costFun_poseSet_sub_supportFun_poseSet_of_bdd R S hAne
      (bddBelow_inner_image hAcpt.isBounded _) hBne hBbdd p d, ← heq]
    exact hγ
  · rintro ⟨c, hc, hBbdd, hle⟩
    have hAbdd := bddBelow_inner_image hAcpt.isBounded (Matrix.toEuclideanLin Rᵀ c)
    rw [← costFun_poseSet_sub_supportFun_poseSet_of_bdd R S hAne hAbdd hBne hBbdd p d] at hle
    have hRA_bdd := bddBelow_inner_image (isBounded_poseSet R hAcpt.isBounded p) c
    have hSB_bdd : BddAbove ((fun y ↦ inner ℝ c y) '' poseSet S B d) := by
      obtain ⟨M, hM⟩ := hBbdd; refine ⟨M + inner ℝ c d, ?_⟩
      rintro _ ⟨z, hz, rfl⟩; obtain ⟨y, hy, rfl⟩ := mem_poseSet_iff.mp hz
      dsimp only; rw [inner_add_right, inner_toEuclideanLin_left]
      exact add_le_add_left (hM (mem_image_of_mem _ hy)) _
    exact hle.trans (costFun_sub_supportFun_le_signedDist_of_bdd
      (nonempty_poseSet R hAne p) (nonempty_poseSet S hBne d) hc hRA_bdd hSB_bdd)

/-- **Remark 1 (Explicit inverse-norm scaling bound for $\gamma > 0$)**: When $\gamma > 0$,
any vector $c \in \mathbb{R}^n$ satisfying
$\gamma \le \mu_{\mathcal{A}}(R^T c) - \sigma_{\mathcal{B}}(S^T c) + c^T (p - d)$
automatically satisfies $0 < \|c\|$ and certifies
$\|c\|^{-1} \gamma \le \mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d)$. -/
theorem inv_norm_mul_le_signedDist_poseSet {n : ℕ} {R S : Matrix (Fin n) (Fin n) ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) {p d c : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hγ : 0 < γ)
    (hle : γ ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
      inner ℝ c (p - d)) :
    0 < ‖c‖ ∧ ‖c‖⁻¹ * γ ≤ signedDist (poseSet R A p) (poseSet S B d) := by
  have hc_ne : c ≠ 0 := by
    intro hc0; subst hc0
    have h0A : costFun A 0 = 0 := by rw [costFun_def]; simp [hAne]
    have h0B : supportFun B 0 = 0 := by rw [supportFun_def]; simp [hBne]
    simp only [map_zero, h0A, h0B, inner_zero_left, sub_self, add_zero] at hle; linarith
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let cUnit : EuclideanSpace ℝ (Fin n) := ‖c‖⁻¹ • c
  have hcUnit_norm : ‖cUnit‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
  have himg : ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
      ((fun x ↦ ‖c‖⁻¹ * inner ℝ v x) '' U) = ‖c‖⁻¹ • ((fun x ↦ inner ℝ v x) '' U) :=
    fun U v ↦ by ext r; simp [mem_smul_set, smul_eq_mul]
  have h1 : costFun A (Matrix.toEuclideanLin Rᵀ cUnit) =
      ‖c‖⁻¹ * costFun A (Matrix.toEuclideanLin Rᵀ c) := by
    simp only [cUnit, map_smul, costFun_def, real_inner_smul_left]
    rw [himg, Real.sInf_smul_of_nonneg (inv_nonneg.mpr hc_pos.le), smul_eq_mul]
  have h2 : supportFun B (Matrix.toEuclideanLin Sᵀ cUnit) =
      ‖c‖⁻¹ * supportFun B (Matrix.toEuclideanLin Sᵀ c) := by
    simp only [cUnit, map_smul, supportFun_def, real_inner_smul_left]
    rw [himg, Real.sSup_smul_of_nonneg (inv_nonneg.mpr hc_pos.le), smul_eq_mul]
  refine ⟨hc_pos, le_signedDist_poseSet_of_exists_unit hAne hAbdd hBne hBbdd
    ⟨cUnit, hcUnit_norm, ?_⟩⟩
  rw [h1, h2, show inner ℝ cUnit (p - d) = ‖c‖⁻¹ * inner ℝ c (p - d) by
    simp only [cUnit, real_inner_smul_left]]
  nlinarith [inv_nonneg.mpr hc_pos.le]

/-- **Remark 1 (Convex ball relaxation for $\gamma > 0$)**: When $\gamma > 0$, relaxing $\|c\| = 1$
to $\|c\| \le 1$ in Lemma 6 forces $c \ne 0$ and guarantees
$\gamma \le \|c\|^{-1} \gamma \le \mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d)$. -/
theorem le_signedDist_poseSet_of_exists_norm_le_one {n : ℕ} {R S : Matrix (Fin n) (Fin n) ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) {p d : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hγ : 0 < γ)
    (hex : ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ ≤ 1 ∧
      γ ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
        inner ℝ c (p - d)) :
    γ ≤ signedDist (poseSet R A p) (poseSet S B d) := by
  obtain ⟨c, hcnorm, hle⟩ := hex
  obtain ⟨hc_pos, hsd⟩ := inv_norm_mul_le_signedDist_poseSet hAne hAbdd hBne hBbdd hγ hle
  have := (one_le_inv₀ hc_pos).mpr hcnorm; exact le_trans (by nlinarith) hsd

/-- **Remark 1 (Strict improvement for $\|c\| < 1$)**: When $\gamma > 0$, a certificate with
$\|c\| < 1$ yields $\gamma < \|c\|^{-1} \gamma \le \mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} +
  d)$. -/
theorem lt_signedDist_poseSet_of_exists_norm_lt_one {n : ℕ} {R S : Matrix (Fin n) (Fin n) ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) {p d : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hγ : 0 < γ)
    (hex : ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ < 1 ∧
      γ ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
        inner ℝ c (p - d)) :
    γ < signedDist (poseSet R A p) (poseSet S B d) := by
  obtain ⟨c, hcnorm, hle⟩ := hex
  obtain ⟨hc_pos, hsd⟩ := inv_norm_mul_le_signedDist_poseSet hAne hAbdd hBne hBbdd hγ hle
  have := (one_lt_inv₀ hc_pos).mpr hcnorm; exact lt_of_lt_of_le (by nlinarith) hsd

/-- **Remark 1 (Unconditional convex ball equivalence for $\gamma > 0$)**: For nonempty compact
convex $\mathcal{A}, \mathcal{B} \subseteq \mathbb{R}^n$ ($n \ge 1$) and $\gamma > 0$,
$\mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d) \ge \gamma$ holds without interior/disjointness
assumptions iff there exists $\|c\| \le 1$ with
$\gamma \le \mu_{\mathcal{A}}(R^T c) - \sigma_{\mathcal{B}}(S^T c) + c^T (p - d)$. -/
theorem le_signedDist_poseSet_iff_exists_norm_le_one {n : ℕ} [NeZero n]
    {R S : Matrix (Fin n) (Fin n) ℝ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcpt : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hBcpt : IsCompact B) (hBne : B.Nonempty) (hBconv : Convex ℝ B)
    {p d : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ) :
    γ ≤ signedDist (poseSet R A p) (poseSet S B d) ↔
      ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ ≤ 1 ∧
        γ ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) - supportFun B (Matrix.toEuclideanLin Sᵀ c) +
          inner ℝ c (p - d) := by
  refine ⟨fun hsd ↦ ?_,
    le_signedDist_poseSet_of_exists_norm_le_one hAne hAcpt.isBounded hBne hBcpt.isBounded hγ⟩
  have hdisj : Disjoint (poseSet R A p) (poseSet S B d) := by
    by_contra hnot
    rw [signedDist_def, setDist_eq_zero_of_inter_nonempty
      (not_disjoint_iff_nonempty_inter.mp hnot)] at hsd
    linarith [penetrationDepth_nonneg (poseSet R A p) (poseSet S B d)]
  obtain ⟨c, hc, hle⟩ := (le_signedDist_poseSet_iff_exists_unit
    hAcpt hAne hAconv hBcpt hBne hBconv (Or.inr hdisj) γ).mp hsd
  exact ⟨c, hc.le, hle⟩

private lemma isBounded_convexHull_iUnion {n nA : ℕ}
    {Asub : Fin nA → Set (EuclideanSpace ℝ (Fin n))} (hAbdd : ∀ i, Bornology.IsBounded (Asub i)) :
    Bornology.IsBounded (convexHull ℝ (⋃ i, Asub i)) := by
  obtain ⟨R, hR⟩ := (Bornology.isBounded_iUnion.mpr hAbdd).subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  exact (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).subset
    (convexHull_min hR (convex_closedBall 0 R))

/-- **Theorem 1 (`\label{smooth_sd_2}`, sufficiency)**: For
$\mathcal{A} = \mathrm{co}(\bigcup_{i \in [n_{\mathcal{A}}]} \mathcal{A}^{(i)})$ and
$\mathcal{B} = \mathrm{co}(\bigcup_{j \in [n_{\mathcal{B}}]} \mathcal{B}^{(j)})$, existence of
$\|c\| = 1$ and $\alpha, \beta \in \mathbb{R}$ with $\alpha \le \mu_{\mathcal{A}^{(i)}}(R^T c)$,
$\sigma_{\mathcal{B}^{(j)}}(S^T c) \le \beta$, and $\gamma \le \alpha - \beta + c^T (p - d)$
implies $\mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d) \ge \gamma$. -/
theorem le_signedDist_poseSet_convexHull_iUnion_of_exists {n nA nB : ℕ} [NeZero nA] [NeZero nB]
    {R S : Matrix (Fin n) (Fin n) ℝ}
    {Asub : Fin nA → Set (EuclideanSpace ℝ (Fin n))}
    {Bsub : Fin nB → Set (EuclideanSpace ℝ (Fin n))}
    (hAne : ∀ i, (Asub i).Nonempty) (hAbdd : ∀ i, Bornology.IsBounded (Asub i))
    (hBne : ∀ j, (Bsub j).Nonempty) (hBbdd : ∀ j, Bornology.IsBounded (Bsub j))
    {p d : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hex : ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ‖c‖ = 1 ∧
      (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin Rᵀ c)) ∧
      (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin Sᵀ c) ≤ β) ∧
      γ ≤ α - β + inner ℝ c (p - d)) :
    γ ≤ signedDist (poseSet R (convexHull ℝ (⋃ i, Asub i)) p)
      (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d) := by
  obtain ⟨c, α, β, hc, hα, hβ, hγ⟩ := hex
  have hα_le : α ≤ costFun (convexHull ℝ (⋃ i, Asub i)) (Matrix.toEuclideanLin Rᵀ c) := by
    rw [costFun_convexHull_iUnion hAne hAbdd]; exact Finset.le_inf' _ _ fun i _ ↦ hα i
  have hβ_ge : supportFun (convexHull ℝ (⋃ j, Bsub j)) (Matrix.toEuclideanLin Sᵀ c) ≤ β := by
    rw [supportFun_convexHull_iUnion hBne hBbdd]; exact Finset.sup'_le _ _ fun j _ ↦ hβ j
  refine le_signedDist_poseSet_of_exists_unit (nonempty_iUnion.mpr ⟨0, hAne 0⟩).convexHull
    (isBounded_convexHull_iUnion hAbdd) (nonempty_iUnion.mpr ⟨0, hBne 0⟩).convexHull
    (isBounded_convexHull_iUnion hBbdd) ⟨c, hc, ?_⟩
  linarith

/-- **Theorem 1 (`\label{smooth_sd_2}`, equivalence)**: For nonempty compact convex sets
$\mathcal{A}^{(i)}, \mathcal{B}^{(j)} \subseteq \mathbb{R}^n$ ($n \ge 1$) with
$\mathcal{A} = \mathrm{co}(\bigcup_{i \in [n_{\mathcal{A}}]} \mathcal{A}^{(i)})$ and
$\mathcal{B} = \mathrm{co}(\bigcup_{j \in [n_{\mathcal{B}}]} \mathcal{B}^{(j)})$,
$\mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d) \ge \gamma$ iff there exist $\|c\| = 1$ and
$\alpha, \beta \in \mathbb{R}$ satisfying the componentwise inequalities of Theorem 1. -/
theorem le_signedDist_poseSet_convexHull_iUnion_iff {n nA nB : ℕ} [NeZero n] [NeZero nA] [NeZero nB]
    {R S : Matrix (Fin n) (Fin n) ℝ}
    {Asub : Fin nA → Set (EuclideanSpace ℝ (Fin n))}
    {Bsub : Fin nB → Set (EuclideanSpace ℝ (Fin n))}
    (hAcpt : ∀ i, IsCompact (Asub i)) (hAne : ∀ i, (Asub i).Nonempty)
    (hBcpt : ∀ j, IsCompact (Bsub j)) (hBne : ∀ j, (Bsub j).Nonempty)
    {p d : EuclideanSpace ℝ (Fin n)}
    (hreg : (interior (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d)).Nonempty ∨
      Disjoint (poseSet R (convexHull ℝ (⋃ i, Asub i)) p)
        (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d)) (γ : ℝ) :
    γ ≤ signedDist (poseSet R (convexHull ℝ (⋃ i, Asub i)) p)
      (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d) ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ‖c‖ = 1 ∧
        (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin Rᵀ c)) ∧
        (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin Sᵀ c) ≤ β) ∧
        γ ≤ α - β + inner ℝ c (p - d) := by
  refine ⟨fun hγ ↦ ?_, le_signedDist_poseSet_convexHull_iUnion_of_exists
    hAne (fun i ↦ (hAcpt i).isBounded) hBne (fun j ↦ (hBcpt j).isBounded)⟩
  obtain ⟨c, hc, hle⟩ := (le_signedDist_poseSet_iff_exists_unit
    (isCompact_iUnion hAcpt).convexHull (nonempty_iUnion.mpr ⟨0, hAne 0⟩).convexHull
    (convex_convexHull ℝ _) (isCompact_iUnion hBcpt).convexHull
    (nonempty_iUnion.mpr ⟨0, hBne 0⟩).convexHull (convex_convexHull ℝ _) hreg γ).mp hγ
  refine ⟨c, costFun (convexHull ℝ (⋃ i, Asub i)) (Matrix.toEuclideanLin Rᵀ c),
    supportFun (convexHull ℝ (⋃ j, Bsub j)) (Matrix.toEuclideanLin Sᵀ c), hc, ?_, ?_, hle⟩
  · intro i; rw [costFun_convexHull_iUnion hAne (fun k ↦ (hAcpt k).isBounded)]
    exact Finset.inf'_le (fun k ↦ costFun (Asub k) (Matrix.toEuclideanLin Rᵀ c)) (Finset.mem_univ i)
  · intro j; rw [supportFun_convexHull_iUnion hBne (fun k ↦ (hBcpt k).isBounded)]
    exact Finset.le_sup' (fun k ↦ supportFun (Bsub k) (Matrix.toEuclideanLin Sᵀ c))
      (Finset.mem_univ j)

/-- **Remark 2 (Single-component reduction of Theorem 1 to Lemma 6)**: When $n_{\mathcal{A}} = 1$
and $n_{\mathcal{B}} = 1$, the existential condition of Theorem 1 is equivalent to that of
Lemma 6 on $\mathcal{A}^{(0)}$ and $\mathcal{B}^{(0)}$ by setting
$\alpha = \mu_{\mathcal{A}^{(0)}}(R^T c)$ and $\beta = \sigma_{\mathcal{B}^{(0)}}(S^T c)$. -/
theorem le_signedDist_poseSet_convexHull_iUnion_one_iff {n : ℕ} {R S : Matrix (Fin n) (Fin n) ℝ}
    (Asub : Fin 1 → Set (EuclideanSpace ℝ (Fin n)))
    (Bsub : Fin 1 → Set (EuclideanSpace ℝ (Fin n)))
    (p d : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    (∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ‖c‖ = 1 ∧
      (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin Rᵀ c)) ∧
      (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin Sᵀ c) ≤ β) ∧
      γ ≤ α - β + inner ℝ c (p - d)) ↔
      (∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
        γ ≤ costFun (Asub 0) (Matrix.toEuclideanLin Rᵀ c) -
          supportFun (Bsub 0) (Matrix.toEuclideanLin Sᵀ c) + inner ℝ c (p - d)) := by
  refine ⟨fun ⟨c, α, β, hc, hα, hβ, hγ⟩ ↦ ⟨c, hc, by linarith [hα 0, hβ 0]⟩,
    fun ⟨c, hc, hγ⟩ ↦ ⟨c, costFun (Asub 0) (Matrix.toEuclideanLin Rᵀ c),
      supportFun (Bsub 0) (Matrix.toEuclideanLin Sᵀ c), hc,
      Fin.forall_fin_one.mpr le_rfl, Fin.forall_fin_one.mpr le_rfl, hγ⟩⟩

end DiscreteAvoidance

/-! ### 3. Polyhedral and ellipsoidal specializations (Section IV-B) -/

section PolyhedraAndEllipsoids

/-- Support function of a singleton `{q}` is `inner ℝ c q`. -/
@[simp] theorem supportFun_singleton {n : ℕ} (q c : EuclideanSpace ℝ (Fin n)) :
    supportFun ({q} : Set (EuclideanSpace ℝ (Fin n))) c = inner ℝ c q := by
  rw [supportFun_def, image_singleton, csSup_singleton]

/-- Cost function of a singleton `{q}` is `inner ℝ c q`. -/
@[simp] theorem costFun_singleton {n : ℕ} (q c : EuclideanSpace ℝ (Fin n)) :
    costFun ({q} : Set (EuclideanSpace ℝ (Fin n))) c = inner ℝ c q := by
  rw [costFun_def, image_singleton, csInf_singleton]

/-- **Section IV-B.1 (Polyhedrons)**: For compact convex polytopes
$\mathcal{A} = \mathrm{co}(\{a_i\}_{i \in [n_{\mathcal{A}}]})$ and
$\mathcal{B} = \mathrm{co}(\{b_j\}_{j \in [n_{\mathcal{B}}]})$,
$\mathrm{sd}(R\mathcal{A} + p, S\mathcal{B} + d) \ge \gamma$ if and only if there exist
$c \in \mathbb{R}^n$ ($\|c\| = 1$) and $\alpha, \beta \in \mathbb{R}$ satisfying
$\alpha \le c^T R a_i$, $c^T S b_j \le \beta$, and $\gamma \le \alpha - \beta + c^T (p - d)$. -/
theorem le_signedDist_polytope_iff {n nA nB : ℕ} [NeZero n] [NeZero nA] [NeZero nB]
    {R S : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n))
    {p d : EuclideanSpace ℝ (Fin n)}
    (hreg : (interior (poseSet S (convexHull ℝ (Set.range b)) d)).Nonempty ∨
      Disjoint (poseSet R (convexHull ℝ (Set.range a)) p)
        (poseSet S (convexHull ℝ (Set.range b)) d)) (γ : ℝ) :
    γ ≤ signedDist (poseSet R (convexHull ℝ (Set.range a)) p)
      (poseSet S (convexHull ℝ (Set.range b)) d) ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ‖c‖ = 1 ∧
        (∀ i, α ≤ inner ℝ c (Matrix.toEuclideanLin R (a i))) ∧
        (∀ j, inner ℝ c (Matrix.toEuclideanLin S (b j)) ≤ β) ∧
        γ ≤ α - β + inner ℝ c (p - d) := by
  have hrA : Set.range a = ⋃ i, ({a i} : Set (EuclideanSpace ℝ (Fin n))) := by ext; simp [eq_comm]
  have hrB : Set.range b = ⋃ j, ({b j} : Set (EuclideanSpace ℝ (Fin n))) := by ext; simp [eq_comm]
  simp only [hrA, hrB] at hreg ⊢
  have hiff := le_signedDist_poseSet_convexHull_iUnion_iff (R := R) (S := S) (p := p) (d := d)
    (fun _ ↦ isCompact_singleton) (fun _ ↦ singleton_nonempty _)
    (fun _ ↦ isCompact_singleton) (fun _ ↦ singleton_nonempty _) hreg γ
  simpa only [costFun_singleton, supportFun_singleton, inner_toEuclideanLin_left] using hiff

/-- Quadratic conjugate identity
$\langle R^T c, P (R^T c) \rangle = \langle c, (R P R^T) c \rangle$. -/
private lemma inner_transpose_mul_self {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (Matrix.toEuclideanLin Rᵀ c) (Matrix.toEuclideanLin P (Matrix.toEuclideanLin Rᵀ c)) =
      inner ℝ c (Matrix.toEuclideanLin (R * P * Rᵀ) c) := by
  rw [inner_toEuclideanLin_right, Matrix.transpose_transpose,
    mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]

/-- Ellipsoid carrier $\mathcal{E}(P) = \{ x \in \mathbb{R}^n \mid x^T P^{-1} x \le 1 \}$,
defined via the canonical centered quadratic ellipsoid `Matrix.quadraticEllipsoid 0 P`. -/
public abbrev ellipsoidSet {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := Matrix.quadraticEllipsoid 0 P

/-- Membership characterization for `ellipsoidSet P`. -/
theorem mem_ellipsoidSet_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoidSet P ↔ inner ℝ x (Matrix.toEuclideanLin P⁻¹ x) ≤ 1 := by simp [ellipsoidSet]

/-- Closedness of `ellipsoidSet P`, delegated to `Matrix.isClosed_quadraticEllipsoid`. -/
theorem isClosed_ellipsoidSet {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : IsClosed (ellipsoidSet P) :=
  Matrix.isClosed_quadraticEllipsoid 0 P

/-- The origin lies in the interior of `ellipsoidSet P`. -/
theorem zero_mem_interior_ellipsoidSet {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (ellipsoidSet P) :=
  mem_interior.mpr ⟨{x | inner ℝ x (Matrix.toEuclideanLin P⁻¹ x) < 1},
    fun _ hx ↦ mem_ellipsoidSet_iff.mpr (le_of_lt hx),
    isOpen_lt (continuous_id.inner (Matrix.toEuclideanLin P⁻¹).continuous_of_finiteDimensional)
      continuous_const, by simp⟩

/-- For a positive definite matrix `P`, `ellipsoidSet P` is nonempty, compact, convex, and has
nonempty interior. -/
theorem ellipsoidSet_props {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (ellipsoidSet P).Nonempty ∧ IsCompact (ellipsoidSet P) ∧ Convex ℝ (ellipsoidSet P) ∧
      (interior (ellipsoidSet P)).Nonempty :=
  ⟨⟨0, Matrix.center_mem_quadraticEllipsoid 0 P⟩, Matrix.isCompact_quadraticEllipsoid 0 hP,
    Matrix.convex_quadraticEllipsoid 0 hP, ⟨0, zero_mem_interior_ellipsoidSet P⟩⟩

/-- **Section IV-B.2 (Ellipsoid support function)**: For $P \in \mathbb{S}^n_{++}$,
$\sigma_{\mathcal{E}(P)}(c) = \sqrt{c^T P c}$. -/
theorem supportFun_ellipsoidSet {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (ellipsoidSet P) c = Real.sqrt (inner ℝ c (Matrix.toEuclideanLin P c)) := by
  obtain ⟨E, -, -, hE⟩ := hP.posSemidef.exists_isLowerTriangular_mul_transpose_self
  have hfac : ellipsoidSet P = Matrix.toEuclideanLin E '' Metric.closedBall 0 1 := by
    rw [ellipsoidSet, Matrix.quadraticEllipsoid_eq_factorizedEllipsoid 0 hP hE,
      Matrix.factorizedEllipsoid_def]
    simp only [zero_add]
  rw [hfac, supportFun_image_toEuclideanLin, supportFun_closedBall_zero zero_le_one, one_mul,
    ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_right, Matrix.transpose_transpose, ← mul_toEuclideanLin_apply, ← hE]

/-- **Section IV-B.2 (Ellipsoid cost function)**: For $P \in \mathbb{S}^n_{++}$,
$\mu_{\mathcal{E}(P)}(c) = -\sqrt{c^T P c}$. -/
theorem costFun_ellipsoidSet {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (c : EuclideanSpace ℝ (Fin n)) :
    costFun (ellipsoidSet P) c = -Real.sqrt (inner ℝ c (Matrix.toEuclideanLin P c)) := by
  rw [costFun_eq_neg_supportFun_neg, supportFun_ellipsoidSet hP]; simp [map_neg]

/-- **Section IV-B.2 (Ellipsoid signed distance condition)**: For $P, Q \in \mathbb{S}^n_{++}$ and
$S \in O(n)$ ($n \ge 1$), $\mathrm{sd}(R\mathcal{E}(P) + p, S\mathcal{E}(Q) + d) \ge \gamma$
iff there exists $\|c\| = 1$ with
$\gamma \le -\sqrt{c^T R P R^T c} - \sqrt{c^T S Q S^T c} + c^T (p - d)$. -/
theorem le_signedDist_ellipsoid_iff {n : ℕ} [NeZero n] {R S : Matrix (Fin n) (Fin n) ℝ}
    (hS_orth : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (p d : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    γ ≤ signedDist (poseSet R (ellipsoidSet P) p) (poseSet S (ellipsoidSet Q) d) ↔
      ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
        γ ≤ -Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R * P * Rᵀ) c)) -
          Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c)) + inner ℝ c (p - d) := by
  obtain ⟨hPne, hPcpt, hPconv, _⟩ := ellipsoidSet_props hP
  obtain ⟨hQne, hQcpt, hQconv, hQint⟩ := ellipsoidSet_props hQ
  rw [le_signedDist_poseSet_iff_exists_unit hPcpt hPne hPconv hQcpt hQne hQconv
    (Or.inl (nonempty_interior_poseSet_of_mem_orthogonalGroup hS_orth hQint d)) γ]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [costFun_ellipsoidSet hP, supportFun_ellipsoidSet hQ,
    inner_transpose_mul_self R P c, inner_transpose_mul_self S Q c]

/-- **Section IV-B.2 (Ellipsoid signed distance condition, $SO(n)$ form)**: Convenience
specialization of `le_signedDist_ellipsoid_iff` for rotation matrices $S \in SO(n)$ ($n \ge 1$). -/
theorem le_signedDist_ellipsoid_iff_of_mem_specialOrthogonalGroup {n : ℕ} [NeZero n]
    {R S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (p d : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    γ ≤ signedDist (poseSet R (ellipsoidSet P) p) (poseSet S (ellipsoidSet Q) d) ↔
      ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
        γ ≤ -Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R * P * Rᵀ) c)) -
          Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c)) + inner ℝ c (p - d) :=
  le_signedDist_ellipsoid_iff hS.1 hP hQ p d γ

/-- **Remark 4 (Square-root smoothing for ellipsoids)**: Adding $\varepsilon > 0$ inside the
ellipsoid square roots yields a strictly conservative certificate
$\mathrm{sd}(R\mathcal{E}(P) + p, S\mathcal{E}(Q) + d) > \gamma$. -/
theorem lt_signedDist_ellipsoid_of_smoothed {n : ℕ} {R S : Matrix (Fin n) (Fin n) ℝ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    {p d : EuclideanSpace ℝ (Fin n)} {γ ε : ℝ} (hε : 0 < ε)
    (hex : ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
      γ ≤ -Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R * P * Rᵀ) c) + ε) -
        Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c) + ε) + inner ℝ c (p - d)) :
    γ < signedDist (poseSet R (ellipsoidSet P) p) (poseSet S (ellipsoidSet Q) d) := by
  obtain ⟨hPne, hPcpt, _, _⟩ := ellipsoidSet_props hP
  obtain ⟨hQne, hQcpt, _, _⟩ := ellipsoidSet_props hQ
  obtain ⟨c, hc, hle⟩ := hex
  have hpos : ∀ (U : Matrix (Fin n) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ}, M.PosDef →
      0 ≤ inner ℝ c (Matrix.toEuclideanLin (U * M * Uᵀ) c) := fun U M hM ↦ by
    rw [← inner_transpose_mul_self U M c, Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using
      hM.posSemidef.dotProduct_mulVec_nonneg (Matrix.toEuclideanLin Uᵀ c).ofLp
  have hlt1 := Real.sqrt_lt_sqrt (hpos R hP) (lt_add_of_pos_right _ hε)
  have hlt2 := Real.sqrt_lt_sqrt (hpos S hQ) (lt_add_of_pos_right _ hε)
  have hstrict : γ < costFun (poseSet R (ellipsoidSet P) p) c -
      supportFun (poseSet S (ellipsoidSet Q) d) c := by
    rw [costFun_poseSet_sub_supportFun_poseSet R S hPne hPcpt.isBounded hQne hQcpt.isBounded,
      costFun_ellipsoidSet hP, supportFun_ellipsoidSet hQ,
      inner_transpose_mul_self R P c, inner_transpose_mul_self S Q c]
    linarith
  exact hstrict.trans_le (costFun_sub_supportFun_le_signedDist
    (nonempty_poseSet R hPne p) (isBounded_poseSet R hPcpt.isBounded p)
    (nonempty_poseSet S hQne d) (isBounded_poseSet S hQcpt.isBounded d) hc)

end PolyhedraAndEllipsoids

/-! ### 4. Unconditional non-degenerate $\mathbb{R}^2$ joint-hypothesis witnesses -/

section Witnesses

private lemma norm_e1_r2 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

private lemma zero_mem_interior_closedBall_r2 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (Metric.closedBall 0 1) := by
  rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self zero_lt_one

/-- Unconditional non-degenerate joint-hypothesis witness in `ℝ²` for Lemma 6
(`le_signedDist_poseSet_iff_exists_unit`). -/
theorem witness_lemma6_r2 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    let d : EuclideanSpace ℝ (Fin 2) := 0
    IsCompact A ∧ A.Nonempty ∧ Convex ℝ A ∧ IsCompact B ∧ B.Nonempty ∧ Convex ℝ B ∧
      ((interior (poseSet S B d)).Nonempty ∨ Disjoint (poseSet R A p) (poseSet S B d)) ∧
      (2 : ℝ) ≤ signedDist (poseSet R A p) (poseSet S B d) ∧
      (∃ c : EuclideanSpace ℝ (Fin 2), ‖c‖ = 1 ∧
        (2 : ℝ) ≤ costFun A (Matrix.toEuclideanLin Rᵀ c) -
          supportFun B (Matrix.toEuclideanLin Sᵀ c) + inner ℝ c (p - d)) := by
  intro R S A B p d
  have hAcpt : IsCompact A := isCompact_closedBall 0 1
  have hAne : A.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hAconv : Convex ℝ A := convex_closedBall 0 1
  have hreg : (interior (poseSet S B d)).Nonempty ∨ Disjoint (poseSet R A p) (poseSet S B d) :=
    Or.inl (nonempty_interior_poseSet_of_mem_orthogonalGroup (one_mem _)
      ⟨0, zero_mem_interior_closedBall_r2⟩ d)
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hRc : ‖Matrix.toEuclideanLin Rᵀ c‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [R, c, Matrix.toEuclideanLin, Fin.sum_univ_two]
  have hSc : ‖Matrix.toEuclideanLin Sᵀ c‖ = 1 := by
    rw [show Sᵀ = 1 from Matrix.transpose_one, one_toEuclideanLin_apply]; exact norm_e1_r2
  have hpd : inner ℝ c (p - d) = 4 := by simp [c, p, d, PiLp.inner_apply, Fin.sum_univ_two]
  have hex : ∃ c' : EuclideanSpace ℝ (Fin 2), ‖c'‖ = 1 ∧
      (2 : ℝ) ≤ costFun A (Matrix.toEuclideanLin Rᵀ c') -
        supportFun B (Matrix.toEuclideanLin Sᵀ c') + inner ℝ c' (p - d) :=
    ⟨c, norm_e1_r2, by
      rw [costFun_closedBall_zero zero_le_one, supportFun_closedBall_zero zero_le_one,
        hRc, hSc, hpd]; norm_num⟩
  exact ⟨hAcpt, hAne, hAconv, hAcpt, hAne, hAconv, hreg,
    (le_signedDist_poseSet_iff_exists_unit hAcpt hAne hAconv hAcpt hAne hAconv hreg 2).mpr hex, hex⟩

/-- Unconditional non-degenerate joint-hypothesis witness in `ℝ²` for Theorem 1
(`le_signedDist_poseSet_convexHull_iUnion_iff`) with `nA = 2` and `nB = 2` nontrivial components. -/
theorem witness_theorem1_r2 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Asub : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall 0 1, Metric.closedBall (WithLp.toLp 2 ![0, 1]) 1]
    let Bsub : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall 0 1, Metric.closedBall (WithLp.toLp 2 ![0, -1]) 1]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let d : EuclideanSpace ℝ (Fin 2) := 0
    (∀ i, IsCompact (Asub i)) ∧ (∀ i, (Asub i).Nonempty) ∧
      (∀ j, IsCompact (Bsub j)) ∧ (∀ j, (Bsub j).Nonempty) ∧
      ((interior (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d)).Nonempty ∨
        Disjoint (poseSet R (convexHull ℝ (⋃ i, Asub i)) p)
          (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d)) ∧
      (3 : ℝ) ≤ signedDist (poseSet R (convexHull ℝ (⋃ i, Asub i)) p)
        (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d) ∧
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ‖c‖ = 1 ∧
        (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin Rᵀ c)) ∧
        (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin Sᵀ c) ≤ β) ∧
        (3 : ℝ) ≤ α - β + inner ℝ c (p - d)) := by
  intro R S Asub Bsub p d
  have hAcpt : ∀ i, IsCompact (Asub i) := fun i ↦ by fin_cases i <;> exact isCompact_closedBall _ 1
  have hAne : ∀ i, (Asub i).Nonempty := fun i ↦ by
    fin_cases i <;> exact Metric.nonempty_closedBall.mpr zero_le_one
  have hBcpt : ∀ j, IsCompact (Bsub j) := fun j ↦ by fin_cases j <;> exact isCompact_closedBall _ 1
  have hBne : ∀ j, (Bsub j).Nonempty := fun j ↦ by
    fin_cases j <;> exact Metric.nonempty_closedBall.mpr zero_le_one
  have hreg : (interior (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d)).Nonempty ∨
      Disjoint (poseSet R (convexHull ℝ (⋃ i, Asub i)) p)
        (poseSet S (convexHull ℝ (⋃ j, Bsub j)) d) :=
    Or.inl (nonempty_interior_poseSet_of_mem_orthogonalGroup (one_mem _)
      ⟨0, interior_mono ((subset_iUnion Bsub 0).trans (subset_convexHull ℝ _))
        zero_mem_interior_closedBall_r2⟩ d)
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hbd : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ c v = 0 →
      ∀ x ∈ Metric.closedBall v 1, (-1 : ℝ) ≤ inner ℝ c x ∧ inner ℝ c x ≤ 1 := fun v hcv x hx ↦ by
    have h1 : |inner ℝ c (x - v)| ≤ 1 := (abs_real_inner_le_norm c (x - v)).trans
      (by rw [norm_e1_r2, one_mul]; simpa [dist_eq_norm] using hx)
    rw [inner_sub_right, hcv, sub_zero] at h1; exact abs_le.mp h1
  have hex : ∃ (c' : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ‖c'‖ = 1 ∧
      (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin Rᵀ c')) ∧
      (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin Sᵀ c') ≤ β) ∧
      (3 : ℝ) ≤ α - β + inner ℝ c' (p - d) := by
    refine ⟨c, -1, 1, norm_e1_r2, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · rw [show Rᵀ = 1 from Matrix.transpose_one, one_toEuclideanLin_apply,
        le_costFun_iff (hAne i) (hAcpt i).isBounded]
      intro x hx; fin_cases i
      · exact (hbd 0 (inner_zero_right c) x hx).1
      · exact (hbd (WithLp.toLp 2 ![0, 1]) (by simp [c, PiLp.inner_apply, Fin.sum_univ_two]) x hx).1
    · rw [show Sᵀ = 1 from Matrix.transpose_one, one_toEuclideanLin_apply,
        supportFun_le_iff (hBne j) (hBcpt j).isBounded]
      intro x hx; fin_cases j
      · exact (hbd 0 (inner_zero_right c) x hx).2
      · exact (hbd (WithLp.toLp 2 ![0, -1])
          (by simp [c, PiLp.inner_apply, Fin.sum_univ_two]) x hx).2
    · have hpd : inner ℝ c (p - d) = 5 := by simp [c, p, d, PiLp.inner_apply, Fin.sum_univ_two]
      linarith
  exact ⟨hAcpt, hAne, hBcpt, hBne, hreg,
    (le_signedDist_poseSet_convexHull_iUnion_iff hAcpt hAne hBcpt hBne hreg 3).mpr hex, hex⟩

/-- Unconditional non-degenerate joint-hypothesis witness in `ℝ²` for ellipsoidal discrete
collision avoidance (`le_signedDist_ellipsoid_iff`,
`le_signedDist_ellipsoid_iff_of_mem_specialOrthogonalGroup`, and
`lt_signedDist_ellipsoid_of_smoothed`) with anisotropic `2 × 2` positive definite matrices. -/
theorem witness_ellipsoid_r2 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
    let d : EuclideanSpace ℝ (Fin 2) := 0
    S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧ P.PosDef ∧ Q.PosDef ∧
      (3 : ℝ) ≤ signedDist (poseSet R (ellipsoidSet P) p) (poseSet S (ellipsoidSet Q) d) ∧
      (1 : ℝ) < signedDist (poseSet R (ellipsoidSet P) p) (poseSet S (ellipsoidSet Q) d) := by
  intro R S P Q p d
  have hS : S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := one_mem _
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hPq : inner ℝ c (Matrix.toEuclideanLin (R * P * Rᵀ) c) = 1 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [R, P, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hQq : inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c) = 4 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [S, Q, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hpd : inner ℝ c (p - d) = 6 := by simp [c, p, d, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨hS, hP, hQ, ?_, ?_⟩
  · rw [le_signedDist_ellipsoid_iff_of_mem_specialOrthogonalGroup hS hP hQ p d 3]
    refine ⟨c, norm_e1_r2, ?_⟩
    rw [hPq, hQq, hpd, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · refine lt_signedDist_ellipsoid_of_smoothed hP hQ zero_lt_one ⟨c, norm_e1_r2, ?_⟩
    rw [hPq, hQq, hpd]
    linarith [Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ 2 ∧ 1 + 1 ≤ 2 ^ 2 by norm_num),
      Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ 3 ∧ 4 + 1 ≤ 3 ^ 2 by norm_num)]

end Witnesses

end Papers.arxiv_2302_09704
