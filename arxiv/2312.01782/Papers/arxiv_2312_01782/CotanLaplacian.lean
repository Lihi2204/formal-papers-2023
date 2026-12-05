module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.DiscreteGeometry
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cotangent Weights, Local Areas, Cotangent Laplacians, and Equilateral Rigidity

Cotangent edge weights, barycentric local vertex areas, unnormalized and area-normalized cotangent
Laplacians (symmetry, positive semidefiniteness, and rank $|V| - 1$), unconditional dual
connectedness of closed triangulated surfaces, and equilateral rigidity for Paul Hafemann and
Boris Vertman, *Extremals of determinants for Laplacians on discrete surfaces*
(`arXiv:2312.01782`).

## Main declarations

* `cotWeight`, `cotWeight_symm`, `cotWeight_self`, `cotWeight_eq_add_of_oppositeVerts`
* `faceArea`, `faceArea_triple`, `faceArea_pos`, `localArea`, `totalArea`,
  `sum_localArea_eq_totalArea`, `localArea_pos`
* `cotanLaplacian`, `normCotanLaplacian`, `cotanLaplacian_mulVec`, `normCotanLaplacian_mulVec`,
  `normCotanLaplacian_eq_diagonal_mul`, `cotanLaplacian_isSymm`, `cotanLaplacian_mulVec_one`,
  `dotProduct_cotanLaplacian_mulVec`, `cotanLaplacian_posSemidef`, `cotanLaplacian_rank_eq`,
  `normCotanLaplacian_rank_eq`
* `FaceAdj`, `IsDualConnected`, `isDualConnected`, `eq_const_of_all_angles_eq_pi_div_three`,
  `cotWeight_eq_of_all_angles_eq_pi_div_three`

## Source correspondence (`HafVer-final.tex`)

* Section 2, `\ref{cotan-def}` & `\eqref{matrix-cotan}`: `cotWeight`, `faceArea`, `localArea`,
  `totalArea`, `cotanLaplacian`, `normCotanLaplacian`, `cotanLaplacian_isSymm`,
  `cotanLaplacian_mulVec_one`, `dotProduct_cotanLaplacian_mulVec`, `cotanLaplacian_posSemidef`,
  `cotanLaplacian_rank_eq`, `normCotanLaplacian_rank_eq`.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology
open scoped Matrix

/-! ### Cotangent Weights, Local Areas, and Cotangent Laplacians -/

section CotanLaplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cotangent edge weight $w_{ij} = \cot \alpha_{ij} + \cot \beta_{ij}$ for an edge
`s(i, j) ∈ T.edges`, and `0` otherwise. -/
noncomputable def cotWeight (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (i j : V) : ℝ :=
  if s(i, j) ∈ T.edges then
    ∑ k ∈ T.oppositeVerts i j, Real.cot (triAngle (l s(i, j)) (l s(i, k)) (l s(j, k)))
  else 0

/-- Definitional unfolding of `cotWeight`. -/
lemma cotWeight_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) (i j : V) :
    cotWeight T l i j = if s(i, j) ∈ T.edges then
      ∑ k ∈ T.oppositeVerts i j, Real.cot (triAngle (l s(i, j)) (l s(i, k)) (l s(j, k)))
    else 0 := by
  rfl

/-- Symmetry of the cotangent edge weights: $w_{ij} = w_{ji}$. -/
lemma cotWeight_symm (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (i j : V) : cotWeight T l i j = cotWeight T l j i := by
  simp only [cotWeight_def, Sym2.eq_swap, T.oppositeVerts_symm]
  split_ifs
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [triAngle_comm_right, Sym2.eq_swap]
  · rfl

/-- Diagonal cotangent weights vanish: $w_{ii} = 0$. -/
@[simp] lemma cotWeight_self (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (i : V) : cotWeight T l i i = 0 := by simp [cotWeight_def, T.not_diag_mem_edges i]

/-- Cotangent weights vanish off `T.edges`. -/
lemma cotWeight_eq_zero_of_notMem (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    {i j : V} (h : s(i, j) ∉ T.edges) : cotWeight T l i j = 0 := by simp [cotWeight_def, h]

private lemma mem_oppositeVerts_of_face (T : DiscreteConformal.TriangulatedSurface V)
    {i j k : V} (hfk : ({i, j, k} : Finset V) ∈ T.faces) : k ∈ T.oppositeVerts i j := by
  have hcard := T.face_card {i, j, k} hfk
  have hne : (({i, j, k} : Finset V) = {i, j}) → False := fun h ↦ by
    have : ({i, j, k} : Finset V).card ≤ 2 := h ▸ Finset.card_le_two; omega
  have hki : k ≠ i := fun h ↦ hne (by ext x; simp [h]; tauto)
  have hkj : k ≠ j := fun h ↦ hne (by ext x; simp [h])
  rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion]
  exact ⟨{i, j, k}, (T.mem_incidentFaces_iff s(i, j) {i, j, k}).mpr
    ⟨hfk, fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩,
    Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, by simp⟩⟩⟩

private lemma oppositeVerts_eq_pair_of_faces (T : DiscreteConformal.TriangulatedSurface V)
    {i j k m : V} (hij : s(i, j) ∈ T.edges) (hkm : k ≠ m)
    (hfk : ({i, j, k} : Finset V) ∈ T.faces) (hfm : ({i, j, m} : Finset V) ∈ T.faces) :
    T.oppositeVerts i j = {k, m} :=
  (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact mem_oppositeVerts_of_face T hfk
    · rw [Finset.mem_singleton] at hx'; exact hx' ▸ mem_oppositeVerts_of_face T hfm)
    (by rw [T.card_oppositeVerts hij, Finset.card_pair hkm])).symm

/-- Explicit two-triangle cotangent weight formula $w_{ij} = \cot \alpha_{ij} + \cot \beta_{ij}$
across the two faces `{i, j, k}` and `{i, j, m}` incident to an edge `s(i, j) ∈ T.edges`. -/
theorem cotWeight_eq_add_of_oppositeVerts (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) {i j k m : V} (hij : s(i, j) ∈ T.edges) (hkm : k ≠ m)
    (hfk : ({i, j, k} : Finset V) ∈ T.faces) (hfm : ({i, j, m} : Finset V) ∈ T.faces) :
    cotWeight T l i j =
      Real.cot (triAngle (l s(i, j)) (l s(i, k)) (l s(j, k))) +
        Real.cot (triAngle (l s(i, j)) (l s(i, m)) (l s(j, m))) := by
  rw [cotWeight_def, ite_eq_left hij, oppositeVerts_eq_pair_of_faces T hij hkm hfk hfm,
    Finset.sum_pair hkm]

/-- Area of a triangular face `f` of `T` under edge lengths `l` (returning `0` if `f ∉ T.faces`). -/
noncomputable def faceArea (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (f : Finset V) : ℝ :=
  if hf : f ∈ T.faces then
    let g := DiscreteConformal.faceVerts f (T.face_card f hf)
    triArea (l s(g 0, g 1)) (l s(g 1, g 2)) (l s(g 2, g 0))
  else 0

/-- Definitional unfolding of `faceArea`. -/
lemma faceArea_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) (f : Finset V) :
    faceArea T l f = if hf : f ∈ T.faces then
      let g := DiscreteConformal.faceVerts f (T.face_card f hf)
      triArea (l s(g 0, g 1)) (l s(g 1, g 2)) (l s(g 2, g 0)) else 0 := by
  rfl

/-- Evaluation of `faceArea` on any ordered triple `{a, b, c} ∈ T.faces` of distinct vertices. -/
theorem faceArea_triple (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    {a b c : V} (hf : ({a, b, c} : Finset V) ∈ T.faces)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    faceArea T l {a, b, c} = triArea (l s(a, b)) (l s(b, c)) (l s(c, a)) := by
  rw [faceArea_def, dite_eq_left hf]
  refine DiscreteConformal.face_symmetric_eq
    (fun x y z ↦ triArea (l s(x, y)) (l s(y, z)) (l s(z, x)))
    (fun x y z ↦ by rw [@Sym2.eq_swap _ x y, @Sym2.eq_swap _ y z, @Sym2.eq_swap _ z x,
      triArea_comm_right])
    (fun x y z ↦ by
      rw [@Sym2.eq_swap _ y z, @Sym2.eq_swap _ z x, @Sym2.eq_swap _ x y, triArea_cycle]
      simp only [triArea_def, triHeronSq_def]; congr 2; ring)
    (DiscreteConformal.faceVerts {a, b, c} (T.face_card {a, b, c} hf))
    ⟨![a, b, c], fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;>
        first | rfl | exact absurd hxy hab | exact absurd hxy hac | exact absurd hxy hbc |
          exact absurd hxy.symm hab | exact absurd hxy.symm hac | exact absurd hxy.symm hbc⟩
    (DiscreteConformal.image_faceVerts {a, b, c} (T.face_card {a, b, c} hf)) (by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.isValue, Fin.exists_fin_zero, or_false, Finset.mem_insert, Finset.mem_singleton]; tauto)

/-- Every face of `T` has strictly positive area under a discrete metric. -/
theorem faceArea_pos (T : DiscreteConformal.TriangulatedSurface V) {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {f : Finset V} (hf : f ∈ T.faces) : 0 < faceArea T l f := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
  obtain ⟨e1, e2, e3, t1, t2, t3⟩ := face_metric_triple T hl hf hab hac hbc
  rw [faceArea_triple T l hf hab hbc hac]; exact triArea_pos e1 e2 e3 t1 t2 t3

/-- Barycentric local vertex area $A_i = \frac{1}{3} \sum_{f \in T_i} \mathrm{Area}(f)$ at
vertex `i : V`. -/
noncomputable def localArea (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (i : V) : ℝ := (1 / 3 : ℝ) * ∑ f ∈ T.facesAt i, faceArea T l f

/-- Definitional unfolding of `localArea`. -/
lemma localArea_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) (i : V) :
    localArea T l i = (1 / 3 : ℝ) * ∑ f ∈ T.facesAt i, faceArea T l f := by
  rfl

/-- Total surface area $\sum_{f \in T} \mathrm{Area}(f)$ of `T` under `l`. -/
noncomputable def totalArea (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) : ℝ := ∑ f ∈ T.faces, faceArea T l f

/-- Definitional unfolding of `totalArea`. -/
lemma totalArea_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) :
    totalArea T l = ∑ f ∈ T.faces, faceArea T l f := by
  rfl

/-- The barycentric local vertex areas sum to the total area of the triangulated surface:
$\sum_{i \in V} A_i = \sum_{f \in T} \mathrm{Area}(f)$. -/
theorem sum_localArea_eq_totalArea (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) : ∑ i : V, localArea T l i = totalArea T l := by
  simp only [localArea_def, T.facesAt_def, Finset.sum_filter, ← Finset.mul_sum]
  rw [Finset.sum_comm, show ∑ f ∈ T.faces, ∑ i : V, (if i ∈ f then faceArea T l f else 0) =
      ∑ f ∈ T.faces, 3 * faceArea T l f from Finset.sum_congr rfl fun f hf ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_univ_mem, T.face_card f hf,
      nsmul_eq_mul]; norm_num, ← Finset.mul_sum, totalArea_def]; ring

/-- Every vertex has strictly positive local area under a discrete metric. -/
theorem localArea_pos (T : DiscreteConformal.TriangulatedSurface V) {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) (i : V) : 0 < localArea T l i := by
  obtain ⟨f, hf, hif⟩ := T.vertex_in_face i
  have hsum : 0 < ∑ f' ∈ T.facesAt i, faceArea T l f' := Finset.sum_pos' (fun f' _ ↦ by
    rw [faceArea_def]; split_ifs
    · exact triArea_nonneg _ _ _
    · exact le_rfl) ⟨f, (T.mem_facesAt_iff i f).mpr ⟨hf, hif⟩, faceArea_pos T hl hf⟩
  rw [localArea_def]; positivity

/-- The discrete cotangent Laplacian matrix $\Delta_{\mathrm{cot}}$ with diagonal entries
$\sum_{k \in V} w_{ik}$ and off-diagonal entries $-w_{ij}$. -/
noncomputable def cotanLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k : V, cotWeight T l i k else -cotWeight T l i j

/-- Definitional unfolding of `cotanLaplacian`. -/
lemma cotanLaplacian_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) :
    cotanLaplacian T l = Matrix.of
      (fun i j ↦ if i = j then ∑ k : V, cotWeight T l i k else -cotWeight T l i j) := by
  rfl

/-- Entrywise evaluation of `cotanLaplacian`. -/
@[simp]
lemma cotanLaplacian_apply (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (i j : V) : cotanLaplacian T l i j =
    if i = j then ∑ k : V, cotWeight T l i k else -cotWeight T l i j := by
  rfl

/-- Diagonal entries of `cotanLaplacian` equal the sum of incident cotangent weights. -/
lemma cotanLaplacian_apply_diag (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (i : V) : cotanLaplacian T l i i = ∑ k : V, cotWeight T l i k := by simp

/-- Off-diagonal entries of `cotanLaplacian` equal the negated cotangent edge weights. -/
lemma cotanLaplacian_apply_offDiag (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) {i j : V} (hij : i ≠ j) :
    cotanLaplacian T l i j = -cotWeight T l i j := by
  rw [cotanLaplacian_apply, ite_eq_right hij]

/-- Action of `cotanLaplacian` on a vertex function $f : V \to \mathbb{R}$:
$(\Delta_{\mathrm{cot}} f)(i) = \sum_{j \in V} w_{ij} (f(i) - f(j))$. -/
theorem cotanLaplacian_mulVec (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (f : V → ℝ) (i : V) :
    (cotanLaplacian T l *ᵥ f) i = ∑ j : V, cotWeight T l i j * (f i - f j) := by
  simp only [Matrix.mulVec, dotProduct, cotanLaplacian_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ show
      (if i = j then ∑ k : V, cotWeight T l i k else -cotWeight T l i j) * f j =
        (if j = i then (∑ k : V, cotWeight T l i k) * f i else 0) -
          cotWeight T l i j * f j from by by_cases hij : i = j <;> simp [hij, Ne.symm],
    Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i _]
  simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- The local-area-normalized cotangent Laplacian matrix $\Delta'_{\mathrm{cot}}$ with entries
$(\Delta'_{\mathrm{cot}})_{ij} = A_i^{-1} (\Delta_{\mathrm{cot}})_{ij}$. -/
noncomputable def normCotanLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (localArea T l i)⁻¹ * cotanLaplacian T l i j

/-- Definitional unfolding of `normCotanLaplacian`. -/
lemma normCotanLaplacian_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) :
    normCotanLaplacian T l =
      Matrix.of (fun i j ↦ (localArea T l i)⁻¹ * cotanLaplacian T l i j) := by
  rfl

/-- Entrywise evaluation of `normCotanLaplacian`. -/
@[simp]
lemma normCotanLaplacian_apply (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (i j : V) :
    normCotanLaplacian T l i j = (localArea T l i)⁻¹ * cotanLaplacian T l i j := by
  rfl

/-- Action of `normCotanLaplacian` on a vertex function $f : V \to \mathbb{R}$:
$(\Delta'_{\mathrm{cot}} f)(i) = A_i^{-1} \sum_{j \in V} w_{ij} (f(i) - f(j))$. -/
theorem normCotanLaplacian_mulVec (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (f : V → ℝ) (i : V) :
    (normCotanLaplacian T l *ᵥ f) i =
      (localArea T l i)⁻¹ * ∑ j : V, cotWeight T l i j * (f i - f j) := by
  rw [← cotanLaplacian_mulVec]
  simp only [Matrix.mulVec, dotProduct, normCotanLaplacian_apply, mul_assoc, ← Finset.mul_sum]

/-- Factorization of `normCotanLaplacian` as a left diagonal scaling of `cotanLaplacian`. -/
theorem normCotanLaplacian_eq_diagonal_mul (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) : normCotanLaplacian T l =
    Matrix.diagonal (fun i ↦ (localArea T l i)⁻¹) * cotanLaplacian T l := by ext i j; simp

/-- The unnormalized cotangent Laplacian `cotanLaplacian T l` is symmetric. -/
theorem cotanLaplacian_isSymm (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) :
    (cotanLaplacian T l).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, cotanLaplacian_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [cotWeight_symm]

/-- Constant functions lie in the kernel of `cotanLaplacian T l`. -/
theorem cotanLaplacian_mulVec_one (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) :
    cotanLaplacian T l *ᵥ (fun _ ↦ 1) = 0 := by ext i; simp [cotanLaplacian_mulVec]

/-- Dirichlet energy quadratic form of `cotanLaplacian T l`:
$v^T \Delta_{\mathrm{cot}} v = \frac{1}{2} \sum_{i, j \in V} w_{ij} (v_i - v_j)^2$. -/
theorem dotProduct_cotanLaplacian_mulVec (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (v : V → ℝ) :
    v ⬝ᵥ (cotanLaplacian T l *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotWeight T l i j * (v i - v j) ^ 2 := by
  have h1 : v ⬝ᵥ (cotanLaplacian T l *ᵥ v) =
      ∑ i : V, ∑ j : V, cotWeight T l i j * v i * (v i - v j) := by
    simp only [dotProduct, cotanLaplacian_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : v ⬝ᵥ (cotanLaplacian T l *ᵥ v) =
      -∑ i : V, ∑ j : V, cotWeight T l i j * v j * (v i - v j) := by
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [cotWeight_symm T l j i]; ring
  linarith [show 2 * (v ⬝ᵥ (cotanLaplacian T l *ᵥ v)) =
      ∑ i : V, ∑ j : V, cotWeight T l i j * (v i - v j) ^ 2 from by
    rw [two_mul]
    conv_lhs => lhs; rw [h1]
    conv_lhs => rhs; rw [h2]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]

/-- When all cotangent edge weights are nonnegative, `cotanLaplacian T l` is positive
semidefinite. -/
theorem cotanLaplacian_posSemidef (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (hw : ∀ i j : V, 0 ≤ cotWeight T l i j) :
    (cotanLaplacian T l).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (cotanLaplacian_isSymm T l) fun x ↦ ?_
  simp only [star_trivial]; rw [dotProduct_cotanLaplacian_mulVec]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw i j) (sq_nonneg _))

private lemma ker_cotanLaplacian_eq_span_one (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (hw : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T l i j) :
    LinearMap.ker (cotanLaplacian T l).mulVecLin = Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
  ext v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hdot : v ⬝ᵥ (cotanLaplacian T l *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [dotProduct_cotanLaplacian_mulVec] at hdot
    have hnonneg : ∀ i j : V, 0 ≤ cotWeight T l i j * (v i - v j) ^ 2 := fun i j ↦ by
      by_cases hij : s(i, j) ∈ T.edges
      · exact mul_nonneg (hw i j hij).le (sq_nonneg _)
      · rw [cotWeight_eq_zero_of_notMem T l hij, zero_mul]
    have hsum_zero : ∑ i : V, ∑ j : V, cotWeight T l i j * (v i - v j) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hnonneg i j] at hsum_zero
    obtain ⟨c, hc⟩ := T.exists_const_of_eq_on_edges v fun i j hij ↦ sub_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        hnonneg i j').mp (hsum_zero i (Finset.mem_univ i)) j (Finset.mem_univ j))).resolve_left
        (hw i j hij).ne'))
    exact ⟨c, funext fun i ↦ by simp [hc i]⟩
  · rintro ⟨c, rfl⟩; rw [Matrix.mulVec_smul, cotanLaplacian_mulVec_one, smul_zero]

private lemma rank_eq_card_sub_one_of_ker_eq_span_one
    (T : DiscreteConformal.TriangulatedSurface V) (M : Matrix V V ℝ)
    (hker_eq : LinearMap.ker M.mulVecLin = Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)}) :
    M.rank = Fintype.card V - 1 := by
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    rw [hker_eq]; obtain ⟨v₀⟩ := T.nonempty
    exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h v₀))
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hker] at hrk; rw [Matrix.rank]; omega

/-- When all edge cotangent weights are strictly positive, `cotanLaplacian T l` has rank
$|V| - 1$. -/
theorem cotanLaplacian_rank_eq (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ)
    (hw : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T l i j) :
    (cotanLaplacian T l).rank = Fintype.card V - 1 :=
  rank_eq_card_sub_one_of_ker_eq_span_one T (cotanLaplacian T l)
    (ker_cotanLaplacian_eq_span_one T l hw)

/-- For a discrete metric with strictly positive edge cotangent weights, `normCotanLaplacian T l`
has rank $|V| - 1$. -/
theorem normCotanLaplacian_rank_eq (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (hl : IsDiscreteMetric T l)
    (hw : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T l i j) :
    (normCotanLaplacian T l).rank = Fintype.card V - 1 := by
  refine rank_eq_card_sub_one_of_ker_eq_span_one T (normCotanLaplacian T l) ?_
  rw [← ker_cotanLaplacian_eq_span_one T l hw]; ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
  exact forall_congr' fun i ↦ by
    rw [normCotanLaplacian_mulVec, cotanLaplacian_mulVec]
    exact mul_eq_zero_iff_left (inv_ne_zero (localArea_pos T hl i).ne')

/-- Dual-graph adjacency relation on faces of `T`: two faces in `T.faces` are adjacent if they
share an edge of `T`. -/
def FaceAdj (T : DiscreteConformal.TriangulatedSurface V) (f₁ f₂ : Finset V) : Prop :=
  f₁ ∈ T.faces ∧ f₂ ∈ T.faces ∧ ∃ e ∈ T.edges, (∀ v ∈ e, v ∈ f₁) ∧ (∀ v ∈ e, v ∈ f₂)

/-- Definitional characterization of `FaceAdj`. -/
lemma faceAdj_def (T : DiscreteConformal.TriangulatedSurface V) (f₁ f₂ : Finset V) :
    FaceAdj T f₁ f₂ ↔
      f₁ ∈ T.faces ∧ f₂ ∈ T.faces ∧ ∃ e ∈ T.edges, (∀ v ∈ e, v ∈ f₁) ∧ (∀ v ∈ e, v ∈ f₂) := by
  exact Iff.rfl

/-- A closed triangulated surface is dual-connected (has no pinch-point singularities) if any two
faces in `T.faces` are connected by a chain of edge-adjacent faces. -/
def IsDualConnected (T : DiscreteConformal.TriangulatedSurface V) : Prop :=
  ∀ f₁ ∈ T.faces, ∀ f₂ ∈ T.faces, Relation.ReflTransGen (FaceAdj T) f₁ f₂

/-- Definitional characterization of `IsDualConnected`. -/
lemma isDualConnected_def (T : DiscreteConformal.TriangulatedSurface V) :
    IsDualConnected T ↔
      ∀ f₁ ∈ T.faces, ∀ f₂ ∈ T.faces, Relation.ReflTransGen (FaceAdj T) f₁ f₂ := by
  exact Iff.rfl

private lemma faceAdj_of_edge_mem (T : DiscreteConformal.TriangulatedSurface V)
    {f₁ f₂ : Finset V} (hf₁ : f₁ ∈ T.faces) (hf₂ : f₂ ∈ T.faces) {i j : V}
    (hij : s(i, j) ∈ T.edges) (hi₁ : i ∈ f₁) (hj₁ : j ∈ f₁) (hi₂ : i ∈ f₂) (hj₂ : j ∈ f₂) :
    FaceAdj T f₁ f₂ := by
  rw [faceAdj_def]
  refine ⟨hf₁, hf₂, s(i, j), hij, fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;>
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

private lemma faceAdj_of_vertexLink_walk (T : DiscreteConformal.TriangulatedSurface V) (v : V)
    {a b : {w : V // s(v, w) ∈ T.edges}} (p : (T.vertexLink v).Walk a b) :
    ∀ {f₁ f₂ : Finset V}, f₁ ∈ T.faces → f₂ ∈ T.faces →
      v ∈ f₁ → a.1 ∈ f₁ → v ∈ f₂ → b.1 ∈ f₂ → Relation.ReflTransGen (FaceAdj T) f₁ f₂ := by
  induction p with
  | @nil u =>
    intro f₁ f₂ hf₁ hf₂ hv₁ hu₁ hv₂ hu₂
    exact Relation.ReflTransGen.single (faceAdj_of_edge_mem T hf₁ hf₂ u.2 hv₁ hu₁ hv₂ hu₂)
  | @cons x y z hadj _ ih =>
    intro f₁ f₂ hf₁ hf₂ hv₁ hx₁ hv₂ hz₂
    have hf_step : ({v, x.1, y.1} : Finset V) ∈ T.faces :=
      ((T.vertexLink_adj_iff v x y).mp hadj).2
    have hstep : FaceAdj T f₁ {v, x.1, y.1} :=
      faceAdj_of_edge_mem T hf₁ hf_step x.2 hv₁ hx₁ (by simp) (by simp)
    exact Relation.ReflTransGen.head hstep (ih hf_step hf₂ (by simp) (by simp) hv₂ hz₂)

private lemma reflTransGen_faceAdj_of_mem_vertex (T : DiscreteConformal.TriangulatedSurface V)
    {v : V} {f₁ f₂ : Finset V} (hf₁ : f₁ ∈ T.faces) (hf₂ : f₂ ∈ T.faces)
    (hv₁ : v ∈ f₁) (hv₂ : v ∈ f₂) : Relation.ReflTransGen (FaceAdj T) f₁ f₂ := by
  have hne₁ : (f₁.erase v).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₁, T.face_card f₁ hf₁]; decide)
  have hne₂ : (f₂.erase v).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₂, T.face_card f₂ hf₂]; decide)
  obtain ⟨w₁, hw₁⟩ := hne₁
  obtain ⟨w₂, hw₂⟩ := hne₂
  have hw₁_ne : v ≠ w₁ := (Finset.ne_of_mem_erase hw₁).symm
  have hw₂_ne : v ≠ w₂ := (Finset.ne_of_mem_erase hw₂).symm
  have hw₁_mem : w₁ ∈ f₁ := Finset.mem_of_mem_erase hw₁
  have hw₂_mem : w₂ ∈ f₂ := Finset.mem_of_mem_erase hw₂
  let a : {w : V // s(v, w) ∈ T.edges} := ⟨w₁, T.edge_mem_of_face f₁ hf₁ v hv₁ w₁ hw₁_mem hw₁_ne⟩
  let b : {w : V // s(v, w) ∈ T.edges} := ⟨w₂, T.edge_mem_of_face f₂ hf₂ v hv₂ w₂ hw₂_mem hw₂_ne⟩
  obtain ⟨p⟩ := T.vertexLink_connected v a b
  exact faceAdj_of_vertexLink_walk T v p hf₁ hf₂ hv₁ hw₁_mem hv₂ hw₂_mem

private lemma reflTransGen_faceAdj_of_graph_walk (T : DiscreteConformal.TriangulatedSurface V)
    {u v : V} (q : T.graph.Walk u v) :
    ∀ {f₁ f₂ : Finset V}, f₁ ∈ T.faces → f₂ ∈ T.faces →
      u ∈ f₁ → v ∈ f₂ → Relation.ReflTransGen (FaceAdj T) f₁ f₂ := by
  induction q with
  | nil =>
    intro f₁ f₂ hf₁ hf₂ hu₁ hv₂
    exact reflTransGen_faceAdj_of_mem_vertex T hf₁ hf₂ hu₁ hv₂
  | @cons x y z hadj _ ih =>
    intro f₁ f₂ hf₁ hf₂ hx₁ hz₂
    obtain ⟨g, hg, hsub⟩ := T.exists_face_of_mem_edges ((T.graph_adj_iff x y).mp hadj)
    exact (reflTransGen_faceAdj_of_mem_vertex T hf₁ hg hx₁
      (hsub x (Sym2.mem_mk_left x y))).trans
      (ih hg hf₂ (hsub y (Sym2.mem_mk_right x y)) hz₂)

/-- Every closed triangulated surface in `DiscreteConformal.TriangulatedSurface` is
dual-connected. -/
theorem isDualConnected (T : DiscreteConformal.TriangulatedSurface V) : IsDualConnected T := by
  rw [isDualConnected_def]
  intro f₁ hf₁ f₂ hf₂
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [T.face_card f₁ hf₁]; decide)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [T.face_card f₂ hf₂]; decide)
  obtain ⟨q⟩ := T.graph_connected u v
  exact reflTransGen_faceAdj_of_graph_walk T q hf₁ hf₂ hu hv

private lemma eq_edges_in_face_of_all_angles_eq_pi_div_three
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hl : IsDiscreteMetric T l)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {f : Finset V} (hf : f ∈ T.faces) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ T.edges) (he₂ : e₂ ∈ T.edges)
    (hsub₁ : ∀ v ∈ e₁, v ∈ f) (hsub₂ : ∀ v ∈ e₂, v ∈ f) : l e₁ = l e₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
  obtain ⟨ha_eq, _, hc_eq⟩ := faceAngleAt_triple_cyclic T l hf hab hac hbc
  obtain ⟨e1, e2, e3, t1, t2, t3⟩ := face_metric_triple T hl hf hab hac hbc
  obtain ⟨h12, h23⟩ := eq_of_triAngle_eq_pi_div_three e1 e2 e3 t1 t2 t3
    (hc_eq ▸ hang {a, b, c} hf c (by simp)) (ha_eq ▸ hang {a, b, c} hf a (by simp))
  have h13 : l s(a, c) = l s(a, b) := by rw [@Sym2.eq_swap _ a c, ← h23, ← h12]
  have h31 : l s(c, a) = l s(a, b) := (@Sym2.eq_swap _ c a) ▸ h13
  have hmem : ∀ e ∈ T.edges, (∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) → l e = l s(a, b) := by
    intro e he hsub; induction e using Sym2.ind with
    | _ u v =>
      have hu : u = a ∨ u = b ∨ u = c := by simpa using hsub u (Sym2.mem_mk_left u v)
      have hv : v = a ∨ v = b ∨ v = c := by simpa using hsub v (Sym2.mem_mk_right u v)
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] <;>
        first | exact absurd (hu.trans hv.symm) (T.ne_of_mem_edges he) |
          simp only [@Sym2.eq_swap _ b a, @Sym2.eq_swap _ c b, h12, h13, h31]
  exact (hmem e₁ he₁ hsub₁).trans (hmem e₂ he₂ hsub₂).symm

/-- Equilateral rigidity: if a discrete metric `l` on a closed triangulated surface `T` induces
angle $\pi / 3$ at every corner of every face, then all edges of `T` have the same positive length
$l_0 > 0$. -/
theorem eq_const_of_all_angles_eq_pi_div_three
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) (hl : IsDiscreteMetric T l)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3) :
    ∃ l₀ > 0, ∀ e ∈ T.edges, l e = l₀ := by
  obtain ⟨e₀, he₀⟩ := T.edges_nonempty
  obtain ⟨f₀, hf₀, hsub₀⟩ := T.exists_face_of_mem_edges he₀
  refine ⟨l e₀, hl.edge_pos he₀, fun e he ↦ ?_⟩
  obtain ⟨f, hf, hsub⟩ := T.exists_face_of_mem_edges he
  have hface_eq : ∀ {f₁ f₂ : Finset V}, Relation.ReflTransGen (FaceAdj T) f₁ f₂ → f₁ ∈ T.faces →
      ∀ {e₁ e₂ : Sym2 V}, e₁ ∈ T.edges → e₂ ∈ T.edges →
        (∀ v ∈ e₁, v ∈ f₁) → (∀ v ∈ e₂, v ∈ f₂) → l e₁ = l e₂ := fun hr ↦ by
    induction hr with
    | refl => exact fun hf₁ _ _ he₁ he₂ hs₁ hs₂ ↦
        eq_edges_in_face_of_all_angles_eq_pi_div_three T l hl hang hf₁ he₁ he₂ hs₁ hs₂
    | @tail f₂ f₃ _ hadj ih =>
      obtain ⟨_, hf₃, emid, hemid, hsmid₂, hsmid₃⟩ := hadj
      exact fun hf₁ _ _ he₁ he₃ hs₁ hs₃ ↦ (ih hf₁ he₁ hemid hs₁ hsmid₂).trans
        (eq_edges_in_face_of_all_angles_eq_pi_div_three T l hl hang hf₃ hemid he₃ hsmid₃ hs₃)
  exact (hface_eq (isDualConnected T f₀ hf₀ f hf) hf₀ he₀ he hsub₀ hsub).symm

/-- At any discrete metric whose face angles all equal $\pi / 3$, every edge cotangent weight
equals $2 / \sqrt{3}$. -/
theorem cotWeight_eq_of_all_angles_eq_pi_div_three
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {i j : V} (hij : s(i, j) ∈ T.edges) : cotWeight T l i j = 2 / Real.sqrt 3 := by
  obtain ⟨k, m, hkm, hki, hkj, hmi, hmj, hfk, hfm, _⟩ := T.exists_opposite_vertices hij
  have ha_opp : ∀ v : V, v ≠ i → v ≠ j → ({i, j, v} : Finset V) ∈ T.faces →
      triAngle (l s(i, j)) (l s(i, v)) (l s(j, v)) = Real.pi / 3 := fun v hvi hvj hfv ↦ by
    have hfeq : ({i, j, v} : Finset V) = {v, i, j} := by ext x; simp; tauto
    have h := hang {i, j, v} hfv v (by simp)
    rw [hfeq, faceAngleAt_triple T l (hfeq ▸ hfv) hvi hvj (T.ne_of_mem_edges hij),
      @Sym2.eq_swap _ v i, @Sym2.eq_swap _ v j] at h; exact h
  have hcot : Real.cot (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  rw [cotWeight_eq_add_of_oppositeVerts T l hij hkm hfk hfm, ha_opp k hki hkj hfk,
    ha_opp m hmi hmj hfm, hcot]; ring

end CotanLaplacians

end Papers.arxiv_2312_01782
