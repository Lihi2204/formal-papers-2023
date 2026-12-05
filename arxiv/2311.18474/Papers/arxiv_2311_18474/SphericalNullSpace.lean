module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.SphericalHessianBlocks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Hessian Null Space, Separating-3-Cycle Witness, and Rotational Null Vectors

This module formalizes the null-space analysis of the spherical conformal Hessian $H$
(`\label{thm:Heigen}` and `\label{remark:rotation}`), together with the separating-3-cycle
bipyramid witness separating neighbor-edge pair diagonal sums from face sums
(`\label{thm:Hquantity}`), under standard Lean axioms.

## Main declarations

* `latitudeNullVec`, `latitudeNullVec_ne_zero`, `hessianBlockPT_mulVec_one`,
  `hessianBlockTT_mulVec_one`, `sphericalHessian_mulVec_latitudeNullVec`: row-sum vanishing of
  $H_{\boldsymbol{\phi}\boldsymbol{\theta}}$ and $H_{\boldsymbol{\theta}\boldsymbol{\theta}}$ and
  containment of $[\mathbf{1}^\top, \mathbf{0}^\top]^\top$ in $\ker H$.
* `bipyramidSurface`, `bipyramidTheta`, `bipyramidPhi`, `bipyramidPhi_mem_Ioo`,
  `isNonDegenerateEmbedding_bipyramid`, `faceCornerH2PP_bipyramid_pos`,
  `hessianBlockPP_bipyramid_ne_sum_neighborPairs`: separating-3-cycle counterexample showing why
  the flag condition is necessary in neighbor-edge pair diagonal sums.
* `tetSphTheta`, `tetSphPhi`, `tetSphTheta_mem_Ioo`, `tetSphPhi_mem_Ioo`, `sphCoordMap_tetSph`,
  `hessianBlockPP_tet_mulVec_one_ne_zero`, `tetRotXNullVec`,
  `sphericalHessian_tet_mulVec_tetRotXNullVec`, `tetRotXNullVec_notMem_span_latitudeNullVec`:
  $H_{\boldsymbol{\phi}\boldsymbol{\phi}} \mathbf{1} \ne \mathbf{0}$ and an independent second
  null vector of $H$ on `regularSphericalTetrahedron` induced by $x$-axis $\mathrm{SO}(3)$
  rotation invariance.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 3.2 (`\label{sec:Hspherical}`, lines 759–879):
* Theorem 3 (`\label{thm:Hquantity}`, lines 759–763, 783–787, 806–810):
  `hessianBlockPP_bipyramid_ne_sum_neighborPairs`.
* Theorem 4 (`\label{thm:Heigen}`, lines 827–875): `latitudeNullVec`,
  `hessianBlockPT_mulVec_one`, `hessianBlockTT_mulVec_one`,
  `sphericalHessian_mulVec_latitudeNullVec`, `hessianBlockPP_tet_mulVec_one_ne_zero`.
* Remark 2 (`\label{remark:rotation}`, lines 877–879): `tetRotXNullVec`,
  `sphericalHessian_tet_mulVec_tetRotXNullVec`, `tetRotXNullVec_notMem_span_latitudeNullVec`.

## Formalization notes

* Lines 759–763, 783–787, 806–810: indexing diagonal sums by neighbor-edge pairs $\{j, k\}$
  requires no non-facial separating 3-cycle at vertex $i$; `bipyramidSurface` strictly separates
  both sums at vertex `2` (`hessianBlockPP_bipyramid_ne_sum_neighborPairs`).
* Theorem 4 (`\label{thm:Heigen}`, lines 828–831) & Remark 2 (lines 877–879): while
  $[\mathbf{1}^\top, \mathbf{0}^\top]^\top \in \ker H$ identically, at a conformal map
  `regularSphericalTetrahedron` longitudinal $x$-axis rotation produces a linearly independent null
  vector `tetRotXNullVec` (`tetRotXNullVec_notMem_span_latitudeNullVec`), so $\dim \ker H > 1$.
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal
open scoped InnerProductSpace Matrix RealInnerProductSpace

section NullSpace

/-- Latitude-rotation null vector $[\mathbf{1}^\top, \mathbf{0}^\top]^\top$ on `Fin 2 × V`. -/
def latitudeNullVec {V : Type*} : Fin 2 × V → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
lemma latitudeNullVec_def {V : Type*} :
    latitudeNullVec (V := V) = fun p ↦ if p.1 = 0 then 1 else 0 := by rfl
@[simp, grind =] lemma latitudeNullVec_apply {V : Type*} (p : Fin 2 × V) :
    latitudeNullVec p = if p.1 = 0 then 1 else 0 := by rfl

/-- On any nonempty vertex set, `latitudeNullVec` is nonzero. -/
theorem latitudeNullVec_ne_zero {V : Type*} [Nonempty V] : latitudeNullVec (V := V) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty V›; intro h; simpa using congrFun h (0, i)

private lemma mulVec_one_eq_diag_add_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (M : Matrix V V ℝ) (i : V)
    (h0 : ∀ j : V, i ≠ j → s(i, j) ∉ T.edges → M i j = 0) :
    (M *ᵥ 1) i = M i i + ∑ j ∈ T.graph.neighborFinset i, M i j := by
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1; symm
  refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj hjn ↦ ?_
  · rw [Finset.mem_erase]; exact ⟨(T.ne_of_mem_edges ((T.graph_adj_iff i j).mp
      ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj))).symm, Finset.mem_univ j⟩
  · rw [SimpleGraph.mem_neighborFinset, T.graph_adj_iff] at hjn
    exact h0 j (Finset.ne_of_mem_erase hj).symm hjn

private lemma row_sum_h2_theta_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (θ φ : V → ℝ) (dI proj : V → V → V → ℝ)
    (hd_swap : ∀ u w m, dI u m w = dI u w m) (hp_swap : ∀ u w m, proj u m w = -proj u w m)
    (hp_cyc : ∀ u w m, proj u u w + proj u w m + proj u m u = 0) (i : V) :
    (∑ F ∈ (T.facesAt i).attach, cornerAngle (fun u w m ↦
        (1 / (4 * triArea (sphCoordMap θ φ u) (sphCoordMap θ φ w) (sphCoordMap θ φ m))) *
          ((2 * dI u w m) * (2 * sphTriAreaDerivTheta θ φ u w m) +
            proj u w m * sphTangentProjA θ φ u w m))
        F.1 (T.face_card F.1 ((T.mem_facesAt_iff i F.1).mp F.2).1) i
        ((T.mem_facesAt_iff i F.1).mp F.2).2) +
    (∑ j ∈ T.graph.neighborFinset i, ∑ k ∈ T.oppositeVerts i j,
      (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k))) *
        ((2 * dI i j k) * (2 * sphTriAreaDerivTheta θ φ j k i) +
          (2 * proj i k i * sphTangentProjA θ φ j j k -
            proj i j k * sphTangentProjA θ φ j k i))) = 0 := by
  rw [sum_neighbor_oppositeVerts_eq_facesAt, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun F _ ↦ ?_; have hFmem := (T.mem_facesAt_iff i F.1).mp F.2
  obtain ⟨j, k, hij, hik, hjk, her, hFeq⟩ := erase_two_of_mem_facesAt T F.2
  rw [her, Finset.sum_pair hjk, show ({j, k} : Finset V).erase j = {k} by simp [hjk],
    show ({j, k} : Finset V).erase k = {j} by grind, Finset.sum_singleton, Finset.sum_singleton]
  rcases F with ⟨Fval, hFval⟩; dsimp only at hFeq ⊢; subst hFeq
  have hca := cornerAngle_triple
    (α := fun u w m ↦ (1 / (4 * triArea (sphCoordMap θ φ u) (sphCoordMap θ φ w)
      (sphCoordMap θ φ m))) * ((2 * dI u w m) * (2 * sphTriAreaDerivTheta θ φ u w m) +
        proj u w m * sphTangentProjA θ φ u w m))
    (fun u w m ↦ by
      rw [triArea_swap_right, hd_swap, sphTriAreaDerivTheta_swap_right, hp_swap,
        sphTangentProjA_swap]; ring)
    hij hik hjk (T.face_card {i, j, k} hFmem.1) hFmem.2
  have hedge : proj i j k * sphTangentProjA θ φ i j k +
      2 * proj i k i * sphTangentProjA θ φ j j k - proj i j k * sphTangentProjA θ φ j k i +
      2 * proj i i j * sphTangentProjA θ φ k j k - proj i j k * sphTangentProjA θ φ k i j =
      2 * sphTangentProjA θ φ j j k * (proj i i j + proj i j k + proj i k i) := by
    simp only [sphTangentProjA_apply]; ring
  rw [hca, triArea_swap_right (sphCoordMap θ φ i) (sphCoordMap θ φ j) (sphCoordMap θ φ k),
    hd_swap i j k, sphTriAreaDerivTheta_swap_right θ φ k i j, hp_swap i i j,
    sphTangentProjA_swap θ φ k j k, hp_swap i j k, sphTangentProjA_swap θ φ k i j]
  linear_combination (1 / (4 * triArea (sphCoordMap θ φ i) (sphCoordMap θ φ j)
    (sphCoordMap θ φ k))) * (4 * dI i j k * sphTriAreaDerivTheta_sum_eq_zero θ φ i j k +
      hedge + 2 * sphTangentProjA θ φ j j k * hp_cyc i j k)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row sums of $H_{\phi\theta}$ vanish: $H_{\phi\theta} \mathbf{1} = \mathbf{0}$. -/
theorem hessianBlockPT_mulVec_one (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    hessianBlockPT T v θ φ *ᵥ 1 = 0 := by
  ext i; rw [Pi.zero_apply, mulVec_one_eq_diag_add_neighbor T _ i
    (fun j hij hn ↦ sphericalHessian_eq_zero_of_not_adj T v θ φ 1 0 hij hn),
    hessianBlockPT_diag_eq T v hf i, Finset.sum_congr rfl fun j hj ↦
      hessianBlockPT_offDiag_eq T v hf
        ((T.graph_adj_iff i j).mp ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj)),
    Finset.sum_sub_distrib]
  have h := row_sum_h2_theta_eq_zero T θ φ (sphTriAreaDerivPhi θ φ) (sphTangentProjB θ φ)
    (sphTriAreaDerivPhi_swap_right θ φ) (sphTangentProjB_swap θ φ)
    (sphTangentProjB_cycle_sum θ φ) i
  have hface : ∀ F : T.facesAt i, faceDiagH2PT T θ φ i F.1 F.2 = cornerAngle (fun u w m ↦
      (1 / (4 * triArea (sphCoordMap θ φ u) (sphCoordMap θ φ w) (sphCoordMap θ φ m))) *
        ((2 * sphTriAreaDerivPhi θ φ u w m) * (2 * sphTriAreaDerivTheta θ φ u w m) +
          sphTangentProjB θ φ u w m * sphTangentProjA θ φ u w m))
      F.1 (T.face_card F.1 ((T.mem_facesAt_iff i F.1).mp F.2).1) i
      ((T.mem_facesAt_iff i F.1).mp F.2).2 := fun F ↦ by
    rw [faceDiagH2PT_def]; congr 2; ext u w m; rw [faceCornerH2PT_apply]
  simp_rw [hface]
  have hcw : (∑ j ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i j *
      (sphV θ φ i * sphX θ φ j - sphU θ φ i * sphY θ φ j)) =
      ∑ x ∈ T.graph.neighborFinset i, diffCotWeight T v (sphCoordMap θ φ) i x *
        (sphV θ φ i * sphX θ φ x - sphU θ φ i * sphY θ φ x) := rfl
  linarith

/-- Row sums of $H_{\theta\theta}$ vanish: $H_{\theta\theta} \mathbf{1} = \mathbf{0}$. -/
theorem hessianBlockTT_mulVec_one (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {θ φ : V → ℝ} (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    hessianBlockTT T v θ φ *ᵥ 1 = 0 := by
  ext i; rw [Pi.zero_apply, mulVec_one_eq_diag_add_neighbor T _ i
    (fun j hij hn ↦ sphericalHessian_eq_zero_of_not_adj T v θ φ 0 0 hij hn),
    hessianBlockTT_diag_eq T v hf i, Finset.sum_congr rfl fun j hj ↦
      hessianBlockTT_offDiag_eq T v hf
        ((T.graph_adj_iff i j).mp ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj)),
    Finset.sum_sub_distrib]
  have h := row_sum_h2_theta_eq_zero T θ φ (sphTriAreaDerivTheta θ φ) (sphTangentProjA θ φ)
    (sphTriAreaDerivTheta_swap_right θ φ) (sphTangentProjA_swap θ φ)
    (sphTangentProjA_cycle_sum θ φ) i
  have hsq : ∀ F : T.facesAt i, faceDiagH2TT T θ φ i F.1 F.2 = cornerAngle (fun u w m ↦
      (1 / (4 * triArea (sphCoordMap θ φ u) (sphCoordMap θ φ w) (sphCoordMap θ φ m))) *
        ((2 * sphTriAreaDerivTheta θ φ u w m) * (2 * sphTriAreaDerivTheta θ φ u w m) +
          sphTangentProjA θ φ u w m * sphTangentProjA θ φ u w m))
      F.1 (T.face_card F.1 ((T.mem_facesAt_iff i F.1).mp F.2).1) i
      ((T.mem_facesAt_iff i F.1).mp F.2).2 := fun F ↦ by
    rw [faceDiagH2TT_def]; congr 1; ext u w m; rw [faceCornerH2TT_apply]; ring
  simp_rw [hsq]; linarith

/-- $[\mathbf{1}^\top, \mathbf{0}^\top]^\top$ lies in the null space of `sphericalHessian`. -/
theorem sphericalHessian_mulVec_latitudeNullVec (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    sphericalHessian T v θ φ *ᵥ latitudeNullVec = 0 := by
  ext ⟨α, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, latitudeNullVec_apply, Pi.zero_apply]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) fun β _ hβ ↦ by simp [hβ]]
  fin_cases α
  · simpa [Matrix.mulVec, dotProduct] using congrFun (hessianBlockTT_mulVec_one T v hf) i
  · simpa [Matrix.mulVec, dotProduct] using congrFun (hessianBlockPT_mulVec_one T v hf) i

end NullSpace

section BipyramidWitness

private def bipyramidEdges : Finset (Sym2 (Fin 5)) :=
  {s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(3, 4), s(2, 4)}

private def bipyramidFaces : Finset (Finset (Fin 5)) :=
  {{0, 2, 3}, {0, 3, 4}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4}, {1, 2, 4}}

/-- Closed genus-0 triangular bipyramid on `Fin 5` whose 3-cycle `{2, 3, 4}` is non-facial. -/
def bipyramidSurface : TriangulatedSurface (Fin 5) where
  edges := bipyramidEdges
  faces := bipyramidFaces
  edge_not_isDiag := by decide
  face_card := by decide
  edge_mem_of_face := by decide
  edge_incident_two_faces := by decide
  vertex_in_face := by decide
  connected := SimpleGraph.Connected.mk fun u v ↦ by
    have h0 (w : Fin 5) : Nonempty ((SimpleGraph.fromEdgeSet ↑bipyramidEdges).Walk 0 w) := by
      fin_cases w
      · exact ⟨.nil⟩
      · refine ⟨.cons (v := 2) ?_ (.cons ?_ .nil)⟩ <;>
          (rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; exact ⟨by decide, by decide⟩)
      all_goals refine ⟨.cons ?_ .nil⟩; rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; decide
    exact ⟨(h0 u).some.reverse.append (h0 v).some⟩
  vertex_link_connected := fun v ↦
    let G := vertexLinkGraph bipyramidEdges bipyramidFaces v
    { preconnected := fun a b ↦ by
        have h : a = b ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b := by revert v a b; decide
        rcases h with rfl | h1 | ⟨c, h1, h2⟩
        · exact ⟨SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)⟩
      nonempty := by
        fin_cases v <;> first | exact ⟨⟨2, by decide⟩⟩ | exact ⟨⟨0, by decide⟩⟩ }

/-- The triangular bipyramid has Euler characteristic $\chi = 2$. -/
@[simp] theorem bipyramidSurface_eulerChar : bipyramidSurface.eulerChar = 2 := by
  rw [TriangulatedSurface.eulerChar_def, Fintype.card_fin,
    show bipyramidSurface.edges.card = 9 by decide,
    show bipyramidSurface.faces.card = 6 by decide]; norm_num

/-- Azimuthal spherical coordinates on `bipyramidSurface`. -/
noncomputable def bipyramidTheta : Fin 5 → ℝ :=
  ![Real.pi / 2, 3 * Real.pi / 2, 0, 2 * Real.pi / 3, 4 * Real.pi / 3]
lemma bipyramidTheta_def : bipyramidTheta =
    ![Real.pi / 2, 3 * Real.pi / 2, 0, 2 * Real.pi / 3, 4 * Real.pi / 3] := by rfl

/-- Interior polar spherical coordinates in $(0, \pi)$ on `bipyramidSurface`. -/
noncomputable def bipyramidPhi : Fin 5 → ℝ :=
  ![Real.pi / 6, 5 * Real.pi / 6, Real.pi / 2, Real.pi / 3, Real.pi / 2]
lemma bipyramidPhi_def : bipyramidPhi =
    ![Real.pi / 6, 5 * Real.pi / 6, Real.pi / 2, Real.pi / 3, Real.pi / 2] := by rfl

/-- Every polar angle of `bipyramidPhi` lies strictly in $(0, \pi)$. -/
theorem bipyramidPhi_mem_Ioo (i : Fin 5) : bipyramidPhi i ∈ Set.Ioo 0 Real.pi := by
  fin_cases i <;> (simp only [bipyramidPhi]; dsimp; constructor <;> linarith [Real.pi_pos])

private noncomputable def bipyramidCart : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt 3
  ![WithLp.toLp 2 ![0, 1 / 2, s / 2], WithLp.toLp 2 ![0, -(1 / 2), -(s / 2)],
    WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-(s / 4), 3 / 4, 1 / 2],
    WithLp.toLp 2 ![-(1 / 2), -(s / 2), 0]]

private lemma sphCoordMap_bipyramid :
    sphCoordMap bipyramidTheta bipyramidPhi = bipyramidCart := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hp1 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  have ht3 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have ht4 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  funext i; refine PiLp.ext fun c ↦ ?_; fin_cases i <;> fin_cases c <;>
    simp [bipyramidTheta, bipyramidPhi, bipyramidCart, ht1, hp1, ht3, ht4, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six] <;> nlinarith [hs]

/-- `sphCoordMap bipyramidTheta bipyramidPhi` is a non-degenerate embedding of
`bipyramidSurface`. -/
theorem isNonDegenerateEmbedding_bipyramid :
    IsNonDegenerateEmbedding bipyramidSurface (sphCoordMap bipyramidTheta bipyramidPhi) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro F hF; rw [sphCoordMap_bipyramid]
  have hcases : F = {0, 2, 3} ∨ F = {0, 3, 4} ∨ F = {0, 2, 4} ∨
      F = {1, 2, 3} ∨ F = {1, 3, 4} ∨ F = {1, 2, 4} := by revert F hF; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [faceArea_triple _ _ (by decide) (by decide) (by decide) hF, ← isNonDegenerateTri_iff,
      isNonDegenerateTri_iff_cross_ne_zero]
     intro h0; have h := congrArg (·.ofLp 2) h0
     simp [bipyramidCart, EuclideanGeometry.euclideanCross_apply, cross_apply] at h
     nlinarith [hs])

/-- On `bipyramidSurface`, the non-face pair `{3, 4}` at `2` has positive `faceCornerH2PP`. -/
theorem faceCornerH2PP_bipyramid_pos :
    0 < faceCornerH2PP bipyramidTheta bipyramidPhi 2 3 4 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA : 0 < triArea (sphCoordMap bipyramidTheta bipyramidPhi 2)
      (sphCoordMap bipyramidTheta bipyramidPhi 3)
      (sphCoordMap bipyramidTheta bipyramidPhi 4) := by
    rw [sphCoordMap_bipyramid, ← isNonDegenerateTri_iff, isNonDegenerateTri_iff_cross_ne_zero]
    intro h0; have h := congrArg (·.ofLp 0) h0
    simp [bipyramidCart, EuclideanGeometry.euclideanCross_apply, cross_apply] at h
    nlinarith [hs]
  have hB : sphTangentProjB bipyramidTheta bipyramidPhi 2 3 4 = -(1 / 2) := by
    simp [sphTangentProjB_apply, bipyramidTheta, bipyramidPhi]
  rw [faceCornerH2PP_apply, hB]
  exact mul_pos (div_pos one_pos (mul_pos (by norm_num) hA))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (by norm_num))

private def bipyramidPairsAt2 : Finset (Finset (Fin 5)) :=
  ((bipyramidSurface.graph.neighborFinset 2).powersetCard 2).filter
    (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ bipyramidSurface.edges)

private lemma bipyramidPairsAt2_eq :
    bipyramidPairsAt2 = {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {3, 4}} := by decide

private lemma bipyramidFacesAt2_eq :
    bipyramidSurface.facesAt 2 = {{0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4}} := by decide

/-- Separating-3-cycle witness on `bipyramidSurface`: `{3, 4}` at `2` is non-facial and causes
the neighbor-edge pair sum to differ from `hessianBlockPP ... 2 2`. -/
theorem hessianBlockPP_bipyramid_ne_sum_neighborPairs :
    (3 : Fin 5) ∈ bipyramidSurface.graph.neighborFinset 2 ∧
      (4 : Fin 5) ∈ bipyramidSurface.graph.neighborFinset 2 ∧
      s((3 : Fin 5), 4) ∈ bipyramidSurface.edges ∧
      ({2, 3, 4} : Finset (Fin 5)) ∉ bipyramidSurface.faces ∧
      hessianBlockPP bipyramidSurface (sphCoordMap bipyramidTheta bipyramidPhi)
          bipyramidTheta bipyramidPhi 2 2 ≠
        ∑ P ∈ (((bipyramidSurface.graph.neighborFinset 2).powersetCard 2).filter
            (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ bipyramidSurface.edges)).attach,
          cornerAngle (faceCornerH2PP bipyramidTheta bipyramidPhi) (insert 2 P.1)
            (insert_neighborPair_card bipyramidSurface (by convert P.2)) 2
            (Finset.mem_insert_self 2 P.1) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [hessianBlockPP_diag_eq _ _ isNonDegenerateEmbedding_bipyramid 2]
  have hcw : ∑ j ∈ bipyramidSurface.graph.neighborFinset 2,
      diffCotWeight bipyramidSurface (sphCoordMap bipyramidTheta bipyramidPhi)
        (sphCoordMap bipyramidTheta bipyramidPhi) 2 j *
        (sphX bipyramidTheta bipyramidPhi 2 * sphX bipyramidTheta bipyramidPhi j +
          sphY bipyramidTheta bipyramidPhi 2 * sphY bipyramidTheta bipyramidPhi j +
          sphZ bipyramidPhi 2 * sphZ bipyramidPhi j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [diffCotWeight_def]
  rw [hcw, add_zero]
  have hL : (∑ F ∈ (bipyramidSurface.facesAt 2).attach,
      faceDiagH2PP bipyramidSurface bipyramidTheta bipyramidPhi 2 F.1 F.2) =
      faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 3 +
        faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 4 +
        faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 3 +
        faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 4 := by
    let g (F : Finset (Fin 5)) : ℝ :=
      if F = {0, 2, 3} then faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 3
      else if F = {0, 2, 4} then faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 4
      else if F = {1, 2, 3} then faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 3
      else faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 4
    have hg : ∀ F ∈ (bipyramidSurface.facesAt 2).attach,
        faceDiagH2PP bipyramidSurface bipyramidTheta bipyramidPhi 2 F.1 F.2 = g F.1 := by
      rintro ⟨F, hF⟩ _
      have hF' : F = {0, 2, 3} ∨ F = {0, 2, 4} ∨ F = {1, 2, 3} ∨ F = {1, 2, 4} := by
        rw [bipyramidFacesAt2_eq] at hF; simpa using hF
      rcases hF' with rfl | rfl | rfl | rfl
      · have heq : ({0, 2, 3} : Finset (Fin 5)) = {2, 0, 3} := by decide
        have hF2 := hF; rw [heq] at hF2
        have hc := faceDiagH2PP_triple bipyramidSurface bipyramidTheta bipyramidPhi
          (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 3)
          (by decide : (0 : Fin 5) ≠ 3) hF2
        rw [faceDiagH2PP_def] at hc ⊢
        simp only [g, ↓reduceIte]; convert hc using 2
      · have heq : ({0, 2, 4} : Finset (Fin 5)) = {2, 0, 4} := by decide
        have hF2 := hF; rw [heq] at hF2
        have hc := faceDiagH2PP_triple bipyramidSurface bipyramidTheta bipyramidPhi
          (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 4)
          (by decide : (0 : Fin 5) ≠ 4) hF2
        rw [faceDiagH2PP_def] at hc ⊢
        simp only [g, show ({0, 2, 4} : Finset (Fin 5)) ≠ {0, 2, 3} by decide, ↓reduceIte]
        convert hc using 2
      · have heq : ({1, 2, 3} : Finset (Fin 5)) = {2, 1, 3} := by decide
        have hF2 := hF; rw [heq] at hF2
        have hc := faceDiagH2PP_triple bipyramidSurface bipyramidTheta bipyramidPhi
          (by decide : (2 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 3)
          (by decide : (1 : Fin 5) ≠ 3) hF2
        rw [faceDiagH2PP_def] at hc ⊢
        simp only [g, show ({1, 2, 3} : Finset (Fin 5)) ≠ {0, 2, 3} by decide,
          show ({1, 2, 3} : Finset (Fin 5)) ≠ {0, 2, 4} by decide, ↓reduceIte]
        convert hc using 2
      · have heq : ({1, 2, 4} : Finset (Fin 5)) = {2, 1, 4} := by decide
        have hF2 := hF; rw [heq] at hF2
        have hc := faceDiagH2PP_triple bipyramidSurface bipyramidTheta bipyramidPhi
          (by decide : (2 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 4)
          (by decide : (1 : Fin 5) ≠ 4) hF2
        rw [faceDiagH2PP_def] at hc ⊢
        simp only [g, show ({1, 2, 4} : Finset (Fin 5)) ≠ {0, 2, 3} by decide,
          show ({1, 2, 4} : Finset (Fin 5)) ≠ {0, 2, 4} by decide,
          show ({1, 2, 4} : Finset (Fin 5)) ≠ {1, 2, 3} by decide, ↓reduceIte]
        convert hc using 2
    rw [Finset.sum_congr rfl hg, Finset.sum_attach (f := g), bipyramidFacesAt2_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [g, show ({0, 2, 4} : Finset (Fin 5)) ≠ {0, 2, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 5)) ≠ {0, 2, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 5)) ≠ {0, 2, 4} by decide,
      show ({1, 2, 4} : Finset (Fin 5)) ≠ {0, 2, 3} by decide,
      show ({1, 2, 4} : Finset (Fin 5)) ≠ {0, 2, 4} by decide,
      show ({1, 2, 4} : Finset (Fin 5)) ≠ {1, 2, 3} by decide]; ring
  have hR : (∑ P ∈ (((bipyramidSurface.graph.neighborFinset 2).powersetCard 2).filter
          (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ bipyramidSurface.edges)).attach,
        cornerAngle (faceCornerH2PP bipyramidTheta bipyramidPhi) (insert 2 P.1)
          (insert_neighborPair_card bipyramidSurface (by convert P.2)) 2
          (Finset.mem_insert_self 2 P.1)) =
      faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 3 +
        faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 4 +
        faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 3 +
        faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 4 +
        faceCornerH2PP bipyramidTheta bipyramidPhi 2 3 4 := by
    let p (P : Finset (Fin 5)) : ℝ :=
      if P = {0, 3} then faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 3
      else if P = {0, 4} then faceCornerH2PP bipyramidTheta bipyramidPhi 2 0 4
      else if P = {1, 3} then faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 3
      else if P = {1, 4} then faceCornerH2PP bipyramidTheta bipyramidPhi 2 1 4
      else faceCornerH2PP bipyramidTheta bipyramidPhi 2 3 4
    have hset : (((bipyramidSurface.graph.neighborFinset 2).powersetCard 2).filter
          (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ bipyramidSurface.edges)) =
        {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {3, 4}} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
        Finset.mem_singleton]
      revert P; decide
    have hp : ∀ P ∈ (((bipyramidSurface.graph.neighborFinset 2).powersetCard 2).filter
          (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ bipyramidSurface.edges)).attach,
        cornerAngle (faceCornerH2PP bipyramidTheta bipyramidPhi) (insert 2 P.1)
          (insert_neighborPair_card bipyramidSurface (by convert P.2)) 2
          (Finset.mem_insert_self 2 P.1) = p P.1 := by
      rintro ⟨P, hP⟩ _
      have hP' : P = {0, 3} ∨ P = {0, 4} ∨ P = {1, 3} ∨ P = {1, 4} ∨ P = {3, 4} := by
        rw [hset] at hP; simpa using hP
      rcases hP' with rfl | rfl | rfl | rfl | rfl
      · simp only [p, ↓reduceIte]
        exact cornerAngle_triple (fun u w m ↦
          faceCornerH2PP_swap_right bipyramidTheta bipyramidPhi u m w)
          (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 3)
          (by decide : (0 : Fin 5) ≠ 3) _ _
      · simp only [p, show ({0, 4} : Finset (Fin 5)) ≠ {0, 3} by decide, ↓reduceIte]
        exact cornerAngle_triple (fun u w m ↦
          faceCornerH2PP_swap_right bipyramidTheta bipyramidPhi u m w)
          (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 4)
          (by decide : (0 : Fin 5) ≠ 4) _ _
      · simp only [p, show ({1, 3} : Finset (Fin 5)) ≠ {0, 3} by decide,
          show ({1, 3} : Finset (Fin 5)) ≠ {0, 4} by decide, ↓reduceIte]
        exact cornerAngle_triple (fun u w m ↦
          faceCornerH2PP_swap_right bipyramidTheta bipyramidPhi u m w)
          (by decide : (2 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 3)
          (by decide : (1 : Fin 5) ≠ 3) _ _
      · simp only [p, show ({1, 4} : Finset (Fin 5)) ≠ {0, 3} by decide,
          show ({1, 4} : Finset (Fin 5)) ≠ {0, 4} by decide,
          show ({1, 4} : Finset (Fin 5)) ≠ {1, 3} by decide, ↓reduceIte]
        exact cornerAngle_triple (fun u w m ↦
          faceCornerH2PP_swap_right bipyramidTheta bipyramidPhi u m w)
          (by decide : (2 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 4)
          (by decide : (1 : Fin 5) ≠ 4) _ _
      · simp only [p, show ({3, 4} : Finset (Fin 5)) ≠ {0, 3} by decide,
          show ({3, 4} : Finset (Fin 5)) ≠ {0, 4} by decide,
          show ({3, 4} : Finset (Fin 5)) ≠ {1, 3} by decide,
          show ({3, 4} : Finset (Fin 5)) ≠ {1, 4} by decide, ↓reduceIte]
        exact cornerAngle_triple (fun u w m ↦
          faceCornerH2PP_swap_right bipyramidTheta bipyramidPhi u m w)
          (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          (by decide : (3 : Fin 5) ≠ 4) _ _
    rw [Finset.sum_congr rfl hp, Finset.sum_attach (f := p), hset,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp [p, show ({0, 4} : Finset (Fin 5)) ≠ {0, 3} by decide,
      show ({1, 3} : Finset (Fin 5)) ≠ {0, 3} by decide,
      show ({1, 3} : Finset (Fin 5)) ≠ {0, 4} by decide,
      show ({1, 4} : Finset (Fin 5)) ≠ {0, 3} by decide,
      show ({1, 4} : Finset (Fin 5)) ≠ {0, 4} by decide,
      show ({1, 4} : Finset (Fin 5)) ≠ {1, 3} by decide,
      show ({3, 4} : Finset (Fin 5)) ≠ {0, 3} by decide,
      show ({3, 4} : Finset (Fin 5)) ≠ {0, 4} by decide,
      show ({3, 4} : Finset (Fin 5)) ≠ {1, 3} by decide,
      show ({3, 4} : Finset (Fin 5)) ≠ {1, 4} by decide]; ring
  rw [hL, hR]; linarith [faceCornerH2PP_bipyramid_pos]

end BipyramidWitness

section TetrahedronNullSpace

/-- Azimuthal spherical coordinates for `regularSphericalTetrahedron` on `Fin 4`. -/
noncomputable def tetSphTheta : Fin 4 → ℝ :=
  ![Real.pi / 4, 7 * Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4]
lemma tetSphTheta_def : tetSphTheta =
    ![Real.pi / 4, 7 * Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4] := by rfl

/-- Polar spherical coordinates for `regularSphericalTetrahedron` on `Fin 4`. -/
noncomputable def tetSphPhi : Fin 4 → ℝ :=
  ![Real.arccos (1 / Real.sqrt 3), Real.arccos (-1 / Real.sqrt 3),
    Real.arccos (-1 / Real.sqrt 3), Real.arccos (1 / Real.sqrt 3)]
lemma tetSphPhi_def : tetSphPhi =
    ![Real.arccos (1 / Real.sqrt 3), Real.arccos (-1 / Real.sqrt 3),
      Real.arccos (-1 / Real.sqrt 3), Real.arccos (1 / Real.sqrt 3)] := by rfl

/-- Every azimuthal angle of `tetSphTheta` lies strictly in $(0, 2\pi)$. -/
theorem tetSphTheta_mem_Ioo (i : Fin 4) : tetSphTheta i ∈ Set.Ioo 0 (2 * Real.pi) := by
  fin_cases i <;> simp [tetSphTheta] <;> constructor <;> linarith [Real.pi_pos]

private lemma inv_sqrt3_lt_one : 1 / Real.sqrt 3 < 1 := by
  rw [div_lt_one (by positivity), ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Every polar angle of `tetSphPhi` lies strictly in $(0, \pi)$. -/
theorem tetSphPhi_mem_Ioo (i : Fin 4) : tetSphPhi i ∈ Set.Ioo 0 Real.pi := by
  have hlt := inv_sqrt3_lt_one; have hp : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hn : (-1 : ℝ) / Real.sqrt 3 = -(1 / Real.sqrt 3) := neg_div _ _
  fin_cases i <;> dsimp [tetSphPhi] <;> first
    | exact ⟨Real.arccos_pos.mpr hlt, Real.arccos_lt_pi.mpr (by linarith)⟩
    | exact ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩

private lemma sin_tetSphPhi_eq (i : Fin 4) : Real.sin (tetSphPhi i) = 2 / Real.sqrt 6 := by
  have hsq (x : ℝ) (hx : x ^ 2 = 1 / 3) : Real.sin (Real.arccos x) = 2 / Real.sqrt 6 := by
    rw [Real.sin_arccos, hx, ← sq_eq_sq₀ (by positivity) (by positivity),
      Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs3' : (-1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases i <;> dsimp [tetSphPhi] <;> first | exact hsq _ hs3 | exact hsq _ hs3'

private lemma cos_tetSphPhi_eq :
    (fun i ↦ Real.cos (tetSphPhi i)) = let s := 1 / Real.sqrt 3; ![s, -s, -s, s] := by
  have hlt := inv_sqrt3_lt_one; have hp : 0 < 1 / Real.sqrt 3 := by positivity
  ext i; fin_cases i <;> dsimp [tetSphPhi] <;> first | exact Real.cos_arccos (by linarith) hlt.le |
    (rw [neg_div]; exact Real.cos_arccos (by linarith) (by linarith))

private lemma cos_sin_tetSphTheta :
    (fun i ↦ Real.cos (tetSphTheta i)) = (let c := Real.sqrt 2 / 2; ![c, c, -c, -c]) ∧
      (fun i ↦ Real.sin (tetSphTheta i)) = (let c := Real.sqrt 2 / 2; ![c, -c, c, -c]) := by
  have h7 : 7 * Real.pi / 4 = -(Real.pi / 4) + 2 * Real.pi := by ring
  have h3 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have h5 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  constructor <;> (ext i; fin_cases i <;>
    simp [tetSphTheta, h7, h3, h5, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four,
      Real.sin_pi_div_four])

private lemma regularSphericalTetrahedron_eq : regularSphericalTetrahedron =
    let s := 1 / Real.sqrt 3
    ![WithLp.toLp 2 ![s, s, s], WithLp.toLp 2 ![s, -s, -s],
      WithLp.toLp 2 ![-s, s, -s], WithLp.toLp 2 ![-s, -s, s]] := rfl

/-- `sphCoordMap tetSphTheta tetSphPhi` equals `regularSphericalTetrahedron`. -/
theorem sphCoordMap_tetSph :
    sphCoordMap tetSphTheta tetSphPhi = regularSphericalTetrahedron := by
  have hmul : Real.sqrt 2 / 2 * (2 / Real.sqrt 6) = (Real.sqrt 3)⁻¹ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow, div_pow, inv_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hcosθ := congrFun cos_sin_tetSphTheta.1; have hsinθ := congrFun cos_sin_tetSphTheta.2
  have hcosφ := congrFun cos_tetSphPhi_eq; rw [regularSphericalTetrahedron_eq]
  funext i; refine PiLp.ext fun c ↦ ?_; fin_cases i <;> fin_cases c <;>
    simp [sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two, hcosθ, hsinθ,
      sin_tetSphPhi_eq, hcosφ, hmul]

private lemma triArea_and_cot_tet {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
        (regularSphericalTetrahedron c) = 2 / Real.sqrt 3 ∧
      triCotOpp (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
        (regularSphericalTetrahedron c) = 1 / Real.sqrt 3 := by
  have hs : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hdist (u w : Fin 4) (huw : u ≠ w) :
      ‖regularSphericalTetrahedron u - regularSphericalTetrahedron w‖ ^ 2 = 8 / 3 := by
    rw [EuclideanSpace.norm_sq_eq, regularSphericalTetrahedron_eq]
    fin_cases u <;> fin_cases w <;> dsimp at huw ⊢ <;> first | contradiction |
      (simp [Fin.sum_univ_three, sq_abs]; ring_nf; rw [hs]; norm_num)
  have hin (u w m : Fin 4) (huw : u ≠ w) (hum : u ≠ m) (hwm : w ≠ m) :
      ⟪regularSphericalTetrahedron u - regularSphericalTetrahedron w,
        regularSphericalTetrahedron w - regularSphericalTetrahedron m⟫_ℝ = -(4 / 3) := by
    have hp : 2 * ⟪regularSphericalTetrahedron u - regularSphericalTetrahedron w,
          regularSphericalTetrahedron w - regularSphericalTetrahedron m⟫_ℝ =
        ‖regularSphericalTetrahedron u - regularSphericalTetrahedron m‖ ^ 2 -
          ‖regularSphericalTetrahedron u - regularSphericalTetrahedron w‖ ^ 2 -
          ‖regularSphericalTetrahedron w - regularSphericalTetrahedron m‖ ^ 2 := by
      rw [show regularSphericalTetrahedron u - regularSphericalTetrahedron m =
        (regularSphericalTetrahedron u - regularSphericalTetrahedron w) +
          (regularSphericalTetrahedron w - regularSphericalTetrahedron m) by abel,
        norm_add_sq_real]; ring
    rw [hdist u m hum, hdist u w huw, hdist w m hwm] at hp; linarith
  have hsq : (2 * triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
      (regularSphericalTetrahedron c)) ^ 2 = (2 * (2 / Real.sqrt 3)) ^ 2 := by
    rw [triArea_sq_eq, hdist a b hab, hdist b c hbc, hin a b c hab hac hbc, mul_pow, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hA : triArea (regularSphericalTetrahedron a) (regularSphericalTetrahedron b)
      (regularSphericalTetrahedron c) = 2 / Real.sqrt 3 := by
    linarith [(sq_eq_sq₀ (mul_nonneg zero_le_two (triArea_nonneg _ _ _)) (by positivity)).mp hsq]
  refine ⟨hA, ?_⟩; rw [triCotOpp_def, hin b c a hbc hab.symm hac.symm, hA]
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- On `regularSphericalTetrahedron`, $H_{\phi\phi} \mathbf{1} \ne \mathbf{0}$. -/
theorem hessianBlockPP_tet_mulVec_one_ne_zero :
    hessianBlockPP tetrahedronSurface regularSphericalTetrahedron tetSphTheta tetSphPhi *ᵥ 1 ≠
      0 := by
  intro h0; have h := congrFun h0 0; rw [Pi.zero_apply] at h
  have hf : IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap tetSphTheta tetSphPhi) :=
    sphCoordMap_tetSph ▸ isNonDegenerateEmbedding_regularSphericalTetrahedron
  rw [mulVec_one_eq_diag_add_neighbor tetrahedronSurface _ 0
    (fun j hij hn ↦ sphericalHessian_eq_zero_of_not_adj _ _ _ _ 1 1 hij hn),
    hessianBlockPP_diag_eq _ _ hf 0, Finset.sum_congr rfl fun j hj ↦
      hessianBlockPP_offDiag_eq _ _ hf ((tetrahedronSurface.graph_adj_iff 0 j).mp
        ((SimpleGraph.mem_neighborFinset tetrahedronSurface.graph 0 j).mp hj))] at h
  have hcw (j : Fin 4) : diffCotWeight tetrahedronSurface regularSphericalTetrahedron
      (sphCoordMap tetSphTheta tetSphPhi) 0 j = 0 := by
    rw [sphCoordMap_tetSph, diffCotWeight_def, sub_self]
  simp only [hcw, zero_mul, sub_zero, Finset.sum_const_zero, add_zero] at h
  have hfaces : (∑ F ∈ (tetrahedronSurface.facesAt 0).attach,
      faceDiagH2PP tetrahedronSurface tetSphTheta tetSphPhi 0 F.1 F.2) =
      faceCornerH2PP tetSphTheta tetSphPhi 0 1 2 + faceCornerH2PP tetSphTheta tetSphPhi 0 1 3 +
        faceCornerH2PP tetSphTheta tetSphPhi 0 2 3 := by
    let g (F : Finset (Fin 4)) : ℝ :=
      if F = {0, 1, 2} then faceCornerH2PP tetSphTheta tetSphPhi 0 1 2
      else if F = {0, 1, 3} then faceCornerH2PP tetSphTheta tetSphPhi 0 1 3
      else faceCornerH2PP tetSphTheta tetSphPhi 0 2 3
    have hg : ∀ F ∈ (tetrahedronSurface.facesAt 0).attach,
        faceDiagH2PP tetrahedronSurface tetSphTheta tetSphPhi 0 F.1 F.2 = g F.1 := by
      rintro ⟨F, hF⟩ _
      have hc : F = {0, 1, 2} ∨ F = {0, 1, 3} ∨ F = {0, 2, 3} := by revert F hF; decide
      rcases hc with rfl | rfl | rfl
      · simpa [g] using faceDiagH2PP_triple _ _ _ (by decide) (by decide) (by decide) hF
      · simpa [g, show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide] using
          faceDiagH2PP_triple _ _ _ (by decide) (by decide) (by decide) hF
      · simpa [g, show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
          show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide] using
          faceDiagH2PP_triple _ _ _ (by decide) (by decide) (by decide) hF
    rw [Finset.sum_congr rfl hg, Finset.sum_attach,
      show tetrahedronSurface.facesAt 0 = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [g, show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide]; ring
  rw [hfaces, show tetrahedronSurface.graph.neighborFinset 0 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show tetrahedronSurface.oppositeVerts 0 1 = {2, 3} by decide,
    show tetrahedronSurface.oppositeVerts 0 2 = {1, 3} by decide,
    show tetrahedronSurface.oppositeVerts 0 3 = {1, 2} by decide,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h
  have hmr : Real.sqrt 2 / 2 * (Real.sqrt 3)⁻¹ = (Real.sqrt 6)⁻¹ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hU : sphU tetSphTheta tetSphPhi = let r := 1 / Real.sqrt 6; ![r, -r, r, -r] := by
    ext i; fin_cases i <;>
      simp [sphU_apply, congrFun cos_sin_tetSphTheta.1, congrFun cos_tetSphPhi_eq, hmr]
  have hV : sphV tetSphTheta tetSphPhi = let r := 1 / Real.sqrt 6; ![r, r, -r, -r] := by
    ext i; fin_cases i <;>
      simp [sphV_apply, congrFun cos_sin_tetSphTheta.2, congrFun cos_tetSphPhi_eq, hmr]
  have hW : sphW tetSphPhi = fun _ ↦ 2 / Real.sqrt 6 := funext sin_tetSphPhi_eq
  have hX : sphX tetSphTheta tetSphPhi = fun i ↦ regularSphericalTetrahedron i 0 :=
    funext fun i ↦ (sphCoordMap_coord_zero _ _ i).symm.trans (by rw [sphCoordMap_tetSph])
  have hY : sphY tetSphTheta tetSphPhi = fun i ↦ regularSphericalTetrahedron i 1 :=
    funext fun i ↦ (sphCoordMap_coord_one _ _ i).symm.trans (by rw [sphCoordMap_tetSph])
  have hZ : sphZ tetSphPhi = fun i ↦ regularSphericalTetrahedron i 2 :=
    funext fun i ↦ (sphCoordMap_coord_two _ _ i).symm.trans (by rw [sphCoordMap_tetSph])
  simp only [faceCornerH2PP_apply, sphTriAreaDerivPhi_apply, sphTangentProjB_apply,
    sphCoordMap_tetSph, hU, hV, hW, hX, hY, hZ] at h
  repeat rw [(triArea_and_cot_tet (by decide) (by decide) (by decide)).1] at h
  repeat rw [(triArea_and_cot_tet (by decide) (by decide) (by decide)).2] at h
  rw [regularSphericalTetrahedron_eq] at h; dsimp at h
  have hs2 : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hs4 : (Real.sqrt 3)⁻¹ ^ 4 = 1 / 9 := by
    rw [show (Real.sqrt 3)⁻¹ ^ 4 = ((Real.sqrt 3)⁻¹ ^ 2) ^ 2 by ring, hs2]; norm_num
  have hr2 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hmul0 := congrArg ((4 * (2 / Real.sqrt 3)) * ·) h; simp only [mul_zero] at hmul0
  ring_nf at hmul0
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  field_simp at hmul0
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3),
    Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)]

/-- Infinitesimal $x$-axis rotation vector in $(\theta, \phi)$ at `(tetSphTheta, tetSphPhi)`. -/
noncomputable def tetRotXNullVec : Fin 2 × Fin 4 → ℝ := fun p ↦
  if p.1 = 0 then
    -Real.cos (tetSphTheta p.2) * (Real.cos (tetSphPhi p.2) / Real.sin (tetSphPhi p.2))
  else -Real.sin (tetSphTheta p.2)
lemma tetRotXNullVec_def : tetRotXNullVec = fun p ↦ if p.1 = 0 then
    -Real.cos (tetSphTheta p.2) * (Real.cos (tetSphPhi p.2) / Real.sin (tetSphPhi p.2))
  else -Real.sin (tetSphTheta p.2) := by rfl
@[simp, grind =] lemma tetRotXNullVec_apply (p : Fin 2 × Fin 4) : tetRotXNullVec p =
    if p.1 = 0 then
      -Real.cos (tetSphTheta p.2) * (Real.cos (tetSphPhi p.2) / Real.sin (tetSphPhi p.2))
    else -Real.sin (tetSphTheta p.2) := by rfl

private noncomputable def rotXSO3 (c : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, Real.cos c, -Real.sin c], ![0, Real.sin c, Real.cos c]], by
    refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.cos_sq_add_sin_sq c]
    · simp [Matrix.det_fin_three]; nlinarith [Real.cos_sq_add_sin_sq c]⟩

private noncomputable def infRotXMap {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) (j : V) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -f j 2, f j 1]

private lemma hasDerivAt_rotXSO3_zero {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ rotateMap (rotXSO3 t).1 f) (infRotXMap f) 0 := by
  have hc0 : ∀ j : V, HasDerivAt (fun t ↦ rotateMap (rotXSO3 t).1 f j 0) (infRotXMap f j 0) 0 :=
    fun j ↦ (hasDerivAt_const 0 (f j 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      by simp [rotateMap_apply, rotXSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three])
  have hc1 : ∀ j : V, HasDerivAt (fun t ↦ rotateMap (rotXSO3 t).1 f j 1) (infRotXMap f j 1) 0 :=
    fun j ↦ by
      have hd := ((Real.hasDerivAt_cos 0).mul_const (f j 1)).fun_sub
        ((Real.hasDerivAt_sin 0).mul_const (f j 2))
      have hd' : HasDerivAt (fun t ↦ Real.cos t * f j 1 - Real.sin t * f j 2)
          (infRotXMap f j 1) 0 := by convert hd using 1; simp [infRotXMap]
      exact hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [rotateMap_apply, rotXSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]; ring)
  have hc2 : ∀ j : V, HasDerivAt (fun t ↦ rotateMap (rotXSO3 t).1 f j 2) (infRotXMap f j 2) 0 :=
    fun j ↦ by
      have hd := ((Real.hasDerivAt_sin 0).mul_const (f j 1)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (f j 2))
      have hd' : HasDerivAt (fun t ↦ Real.sin t * f j 1 + Real.cos t * f j 2)
          (infRotXMap f j 2) 0 := by convert hd using 1; simp [infRotXMap]
      exact hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [rotateMap_apply, rotXSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three])
  have hj : ∀ j : V, HasDerivAt (fun t ↦ rotateMap (rotXSO3 t).1 f j) (infRotXMap f j) 0 := by
    intro j
    have h0 := (hc0 j).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have h1 := (hc1 j).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    have h2 := (hc2 j).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hsum := (h0.fun_add h1).fun_add h2
    have heq : ∀ v : EuclideanSpace ℝ (Fin 3),
        v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = v := fun v ↦ by
      ext c; fin_cases c <;> simp
    exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      (heq (rotateMap (rotXSO3 t).1 f j)).symm)).congr_deriv (heq (infRotXMap f j))
  convert (hasFDerivAt_pi.mpr fun j ↦ (hj j).hasFDerivAt).hasDerivAt
  ext j; simp

private lemma cartesianHessianL2_mulVec_infRotXMap {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) :
    cartesianHessianL2 T f *ᵥ (fun q ↦ infRotXMap f q.2 q.1) = 0 := by
  have hrot0 : rotateMap (rotXSO3 0).1 f = f := by
    ext j c; fin_cases c <;>
      simp [rotateMap_apply, rotXSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  have hgrad0 (i ℓ : V) : ∑ j : V, ⟪cotWeightGrad T f i ℓ j, infRotXMap f j⟫_ℝ = 0 := by
    have hfw : HasFDerivAt (fun g ↦ cotWeight T g i ℓ) (vertexGradCLM (cotWeightGrad T f i ℓ))
        (rotateMap (rotXSO3 0).1 f) := hrot0.symm ▸ hasFDerivAt_cotWeight T hf i ℓ
    have hcomp : HasDerivAt (fun t : ℝ ↦ cotWeight T (rotateMap (rotXSO3 t).1 f) i ℓ)
        (vertexGradCLM (cotWeightGrad T f i ℓ) (infRotXMap f)) 0 := by
      simpa [Function.comp_def] using hfw.comp_hasDerivAt 0 (hasDerivAt_rotXSO3_zero f)
    have hconst : HasDerivAt (fun t : ℝ ↦ cotWeight T (rotateMap (rotXSO3 t).1 f) i ℓ) 0 0 := by
      simpa only [cotWeight_specialOrthogonalGroup] using
        hasDerivAt_const (0 : ℝ) (cotWeight T f i ℓ)
    simpa [vertexGradCLM_apply] using hcomp.unique hconst
  ext ⟨a, i⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cartesianHessianL2_apply,
    cartesianL2Block_apply, Pi.zero_apply]
  trans ∑ ℓ ∈ T.graph.neighborFinset i,
    ∑ b : Fin 3, ∑ j : V, (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b * infRotXMap f j b
  · simp_rw [Finset.sum_mul]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hin : ∑ b : Fin 3, ∑ j : V, (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b *
        infRotXMap f j b =
          (f i a - f ℓ a) * ∑ j : V, ⟪cotWeightGrad T f i ℓ j, infRotXMap f j⟫_ℝ := by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hin, hgrad0 i ℓ, mul_zero]

private lemma sphericalJacobian_tet_mulVec_tetRotXNullVec :
    sphericalJacobian tetSphTheta tetSphPhi *ᵥ tetRotXNullVec =
      fun q ↦ infRotXMap regularSphericalTetrahedron q.2 q.1 := by
  ext ⟨a, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sphericalJacobian_apply,
    tetRotXNullVec_apply]
  have hsum (β : Fin 2) : (∑ j : Fin 4,
      (if i = j then
          if β = 0 then sphTangentThetaPoint (tetSphTheta i) (tetSphPhi i) a
          else sphTangentPhiPoint (tetSphTheta i) (tetSphPhi i) a
        else 0) *
        if β = 0 then
          -Real.cos (tetSphTheta j) * (Real.cos (tetSphPhi j) / Real.sin (tetSphPhi j))
        else -Real.sin (tetSphTheta j)) =
      (if β = 0 then sphTangentThetaPoint (tetSphTheta i) (tetSphPhi i) a
        else sphTangentPhiPoint (tetSphTheta i) (tetSphPhi i) a) *
        if β = 0 then
          -Real.cos (tetSphTheta i) * (Real.cos (tetSphPhi i) / Real.sin (tetSphPhi i))
        else -Real.sin (tetSphTheta i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by simp [hji.symm]]; simp
  simp_rw [hsum]
  have hsin_ne : Real.sin (tetSphPhi i) ≠ 0 := by rw [sin_tetSphPhi_eq]; positivity
  have hf_eq : regularSphericalTetrahedron i = sphCoordPoint (tetSphTheta i) (tetSphPhi i) := by
    rw [← sphCoordMap_tetSph]; rfl
  rw [Fin.sum_univ_two]; simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, infRotXMap, hf_eq]
  fin_cases a
  · simp [sphTangentThetaPoint_zero, sphTangentPhiPoint_zero]; field_simp [hsin_ne]; ring
  · simp [sphTangentThetaPoint_one, sphTangentPhiPoint_one, sphCoordPoint_two]
    field_simp [hsin_ne]
    linear_combination -Real.cos (tetSphPhi i) * Real.cos_sq_add_sin_sq (tetSphTheta i)
  · simp only [Fin.reduceFinMk, sphTangentThetaPoint_two, neg_mul, mul_neg, zero_mul, neg_zero,
      sphTangentPhiPoint_two, neg_neg, zero_add, Fin.isValue, sphCoordPoint_two,
      sphCoordPoint_one, Matrix.cons_val]
    exact mul_comm _ _

/-- At `v = f = regularSphericalTetrahedron`, `tetRotXNullVec` is a null vector of
`sphericalHessian` arising from longitudinal $x$-axis rotation invariance. -/
theorem sphericalHessian_tet_mulVec_tetRotXNullVec :
    sphericalHessian tetrahedronSurface regularSphericalTetrahedron tetSphTheta tetSphPhi *ᵥ
      tetRotXNullVec = 0 := by
  have hD : diffLaplacian tetrahedronSurface regularSphericalTetrahedron
      (sphCoordMap tetSphTheta tetSphPhi) = 0 := by
    rw [sphCoordMap_tetSph, diffLaplacian_def, sub_self]
  have hH1 : sphericalHessianH1 tetrahedronSurface regularSphericalTetrahedron
      tetSphTheta tetSphPhi = 0 := by
    ext ⟨α, i⟩ ⟨β, j⟩
    rw [sphericalHessianH1_entry_eq_diffLaplacian_mul_inner, hD]; simp
  have hK : sphericalHessianK tetrahedronSurface regularSphericalTetrahedron
      tetSphTheta tetSphPhi = 0 := by
    ext ⟨α, i⟩ ⟨β, j⟩; simp [sphericalHessianK_apply, sphP_apply, sphQ_apply, sphR_apply, hD]
  rw [sphericalHessian_def, hH1, hK, zero_sub, sub_zero, Matrix.neg_mulVec, sphericalHessianH2_def,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sphericalJacobian_tet_mulVec_tetRotXNullVec, sphCoordMap_tetSph,
    cartesianHessianL2_mulVec_infRotXMap _ isNonDegenerateEmbedding_regularSphericalTetrahedron,
    Matrix.mulVec_zero, neg_zero]

/-- `tetRotXNullVec` is linearly independent of `latitudeNullVec`. -/
theorem tetRotXNullVec_notMem_span_latitudeNullVec :
    tetRotXNullVec ∉ Submodule.span ℝ ({latitudeNullVec} : Set (Fin 2 × Fin 4 → ℝ)) := by
  rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
  have h := congrFun hc (1, 0)
  simp only [Pi.smul_apply, latitudeNullVec_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    smul_eq_mul, mul_zero, tetRotXNullVec_apply, tetSphTheta, Matrix.cons_val_zero,
    Real.sin_pi_div_four] at h
  linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]

end TetrahedronNullSpace

end Papers.arxiv_2311_18474
