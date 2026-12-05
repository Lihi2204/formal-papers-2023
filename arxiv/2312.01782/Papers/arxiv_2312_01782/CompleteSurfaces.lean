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

public import Papers.arxiv_2312_01782.ExtremalDeterminants
public import PaperLib.Geometry.DiscreteConformal.SurfaceExamples

/-!
# Complete Triangulations: Tetrahedron (`K_4`) and Császár Torus (`K_7`)

Shared concrete-surface helpers and complete-graph surface instantiations on canonical
`PaperLib` triangulations (`DiscreteConformal.tetrahedronSurface` and
`DiscreteConformal.csaszarTorus`) from Paul Hafemann and Boris Vertman, *Extremals of determinants
for Laplacians on discrete surfaces* (`arXiv:2312.01782`):

## Main declarations

* Shared helpers: `faceAngleAt_const`, `vertexLinkGraph_connected_of_list`,
  `totalArea_map_equiv`, `edgePerturb_diff_zero_deriv`, `deriv_totalArea_eq_zero_of_even`.
* Regular tetrahedron (`DiscreteConformal.tetrahedronSurface`, `K_4` on `S^2`, Figure
  `\ref{pyradjazenz}`): `tetrahedronSurface_complete`,
  `tetrahedron_stationary_log_det_cotanLaplacian`,
  `tetrahedron_stationary_log_det_normCotanLaplacian`, `tetrahedronOppositeEdgePerturb`, and the
  premise-free area-preserving stationary witness
  `tetrahedron_oppositeEdgePerturb_stationary_normCotanLaplacian`.
* Császár polyhedron (`DiscreteConformal.csaszarTorus`, `K_7` on `T^2`, Figures `\ref{pyradjazenz}`
  and `\ref{csaszar-uni}`): `csaszarTorus_complete`, `csaszarTorus_fig1_faces_equiv`,
  `csaszarTorus_stationary_log_det_cotanLaplacian`,
  `csaszarTorus_stationary_log_det_normCotanLaplacian`.

## Source correspondence (`HafVer-final.tex`)

* Section 1.1, Figures `\ref{pyradjazenz}` & `\ref{csaszar-uni}` (lines 174–265), and Section 5
  (Theorem `\ref{main1}` / `\ref{sphth}`): `tetrahedronSurface_complete`,
  `tetrahedron_stationary_log_det_cotanLaplacian`,
  `tetrahedron_stationary_log_det_normCotanLaplacian`,
  `tetrahedron_oppositeEdgePerturb_stationary_normCotanLaplacian`, `csaszarTorus_complete`,
  `csaszarTorus_fig1_faces_equiv`, `csaszarTorus_stationary_log_det_cotanLaplacian`,
  `csaszarTorus_stationary_log_det_normCotanLaplacian`.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology

/-! ### Shared Concrete-Surface Helpers -/

section ConcreteSurfaceHelpers

/-- Every corner angle of any triangular face under an edge-length assignment constant equal to
`c > 0` on `T.edges` equals $\pi / 3$. -/
lemma faceAngleAt_const {V : Type*} [Fintype V] [DecidableEq V]
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) {c : ℝ} (hc : 0 < c)
    (hl : ∀ e ∈ T.edges, l e = c) {f : Finset V} (hf : f ∈ T.faces) {i : V} (hi : i ∈ f) :
    faceAngleAt T l f i = Real.pi / 3 := by
  obtain ⟨j, k, hjk, herase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hi, T.face_card f hf])
  have hj : j ∈ f := Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_self j {k})
  have hk : k ∈ f :=
    Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
  have hij : i ≠ j := (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_self j {k})).symm
  have hik : i ≠ k :=
    (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))).symm
  have hfeq := triple_eq_of_mem T hf hi hj hk hij hik hjk
  rw [hfeq, faceAngleAt_triple T l (hfeq ▸ hf) hij hik hjk,
    hl _ (T.edge_mem_of_face f hf j hj k hk hjk),
    hl _ (T.edge_mem_of_face f hf i hi j hj hij),
    hl _ (T.edge_mem_of_face f hf i hi k hk hik), triAngle_const hc]

/-- Connectivity of `DiscreteConformal.vertexLinkGraph edges faces v` proved by exhibiting a
nonempty vertex-link walk list covering all neighbors of `v`. -/
lemma vertexLinkGraph_connected_of_list {V : Type*} [DecidableEq V]
    {edges : Finset (Sym2 V)} {faces : Finset (Finset V)} {v : V}
    (l : List V) (hl : l ≠ [])
    (hedge : ∀ x ∈ l, s(v, x) ∈ edges)
    (hchain : ∀ i : Fin (l.length - 1),
      l[i.1] ≠ l[i.1 + 1] ∧ ({v, l[i.1], l[i.1 + 1]} : Finset V) ∈ faces)
    (hcov : ∀ w : V, s(v, w) ∈ edges → w ∈ l) :
    (DiscreteConformal.vertexLinkGraph edges faces v).Connected := by
  let G := DiscreteConformal.vertexLinkGraph edges faces v
  let r : {w : V // s(v, w) ∈ edges} :=
    ⟨l[0]'(List.length_pos_iff.mpr hl), hedge _ (List.getElem_mem _)⟩
  have hreach_idx : ∀ i (hi : i < l.length),
      G.Reachable r ⟨l[i], hedge _ (List.getElem_mem hi)⟩ := by
    intro i; induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl r
    | succ k ih =>
      intro hk
      obtain ⟨hne, hface⟩ := hchain ⟨k, by omega⟩
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [DiscreteConformal.vertexLinkGraph_adj_iff]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), hface⟩
  refine { nonempty := ⟨r⟩, preconnected := fun a b ↦ ?_ }
  obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp (hcov a.1 a.2)
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp (hcov b.1 b.2)
  have ha_eq : (⟨l[i], hedge _ (List.getElem_mem hi)⟩ : {w : V // s(v, w) ∈ edges}) = a :=
    Subtype.ext hai
  have hb_eq : (⟨l[j], hedge _ (List.getElem_mem hj)⟩ : {w : V // s(v, w) ∈ edges}) = b :=
    Subtype.ext hbj
  exact (ha_eq ▸ hreach_idx i hi).symm.trans (hb_eq ▸ hreach_idx j hj)

private lemma deriv_eq_zero_of_even {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (heven : ∀ ε : ℝ, f (-ε) = f ε) : deriv f 0 = 0 := by
  have hf0 : HasDerivAt f (deriv f 0) (-id (0 : ℝ)) := by simpa using hf.hasDerivAt
  have hcomp := hf0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
  have heq := hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ (heven ε).symm)
  have hunique := heq.unique hf.hasDerivAt
  simp only [mul_neg, mul_one] at hunique
  linarith

/-- Invariance of `totalArea T` under an automorphism `σ : V ≃ V` preserving `T.faces` when
edge-length assignments satisfy `l₁ s(σ u, σ v) = l₂ s(u, v)`. -/
lemma totalArea_map_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (T : DiscreteConformal.TriangulatedSurface V) (σ : V ≃ V)
    (hfaces : ∀ f : Finset V, f.map σ.toEmbedding ∈ T.faces ↔ f ∈ T.faces)
    (l₁ l₂ : Sym2 V → ℝ) (hl : ∀ u v : V, l₁ s(σ u, σ v) = l₂ s(u, v)) :
    totalArea T l₁ = totalArea T l₂ := by
  have hface_eq : ∀ f ∈ T.faces, faceArea T l₁ (f.map σ.toEmbedding) = faceArea T l₂ f := by
    intro f hf
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
    have hmap : ({a, b, c} : Finset V).map σ.toEmbedding = {σ a, σ b, σ c} := by
      ext x; simp
    have hfσ : {σ a, σ b, σ c} ∈ T.faces := hmap ▸ (hfaces {a, b, c}).mpr hf
    rw [hmap, faceArea_triple T l₁ hfσ (σ.injective.ne hab) (σ.injective.ne hbc)
      (σ.injective.ne hac), faceArea_triple T l₂ hf hab hbc hac, hl a b, hl b c, hl c a]
  rw [totalArea_def, totalArea_def]
  refine (Finset.sum_nbij (fun f ↦ f.map σ.toEmbedding)
    (fun f hf ↦ (hfaces f).mpr hf)
    (fun f₁ _ f₂ _ h ↦ Finset.map_injective σ.toEmbedding h)
    (fun g hg ↦ ⟨g.map σ.symm.toEmbedding, ?_, ?_⟩)
    fun f hf ↦ (hface_eq f hf).symm).symm
  · have hinv : (g.map σ.symm.toEmbedding).map σ.toEmbedding = g := by
      ext x; simp
    exact (hfaces _).mp (hinv.symm ▸ hg)
  · ext x; simp

/-- Differentiability at `0`, unit evaluation at `0`, and unit slope at `e₁` for the balanced
opposite-edge perturbation family `fun ε e ↦ if e = e₁ then 1 + ε else if e = e₂ then 1 - ε
else 1`. -/
lemma edgePerturb_diff_zero_deriv {V : Type*} [DecidableEq V] (e₁ e₂ : Sym2 V) :
    let l : ℝ → Sym2 V → ℝ := fun ε e ↦ if e = e₁ then 1 + ε else if e = e₂ then 1 - ε else 1
    (∀ e : Sym2 V, DifferentiableAt ℝ (fun ε ↦ l ε e) 0) ∧
      l 0 = (fun _ ↦ 1) ∧ deriv (fun ε ↦ l ε e₁) 0 = 1 := by
  dsimp only
  refine ⟨fun e ↦ ?_, by ext e; split_ifs <;> ring, ?_⟩
  · split_ifs
    · exact (differentiableAt_const 1).add differentiableAt_id
    · exact (differentiableAt_const 1).sub differentiableAt_id
    · exact differentiableAt_const 1
  · simp

/-- Any edgewise differentiable family `l` with `l 0 e = 1` on `T.edges` and even total area
`totalArea T (l (-ε)) = totalArea T (l ε)` preserves total area to first order at `0`. -/
lemma deriv_totalArea_eq_zero_of_even {V : Type*} [Fintype V] [DecidableEq V]
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ T.edges, l 0 e = 1)
    (heven : ∀ ε : ℝ, totalArea T (l (-ε)) = totalArea T (l ε)) :
    deriv (fun ε ↦ totalArea T (l ε)) 0 = 0 := by
  refine deriv_eq_zero_of_even ?_ heven
  have hsum : DifferentiableAt ℝ (fun ε ↦ ∑ i : V, localArea T (l ε) i) 0 :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦ differentiableAt_localArea T l
      hl_diff (isDiscreteMetric_of_eq_on_edges T zero_lt_one hl0) i
  simpa only [sum_localArea_eq_totalArea] using hsum

end ConcreteSurfaceHelpers

/-! ### Complete Triangulations: Tetrahedron (`K_4`) and Császár Torus (`K_7`) -/

section CompleteTriangulations

/-- The 1-skeleton of `DiscreteConformal.tetrahedronSurface` is the complete graph `K_4`. -/
theorem tetrahedronSurface_complete :
    ∀ i j : Fin 4, i ≠ j → DiscreteConformal.tetrahedronSurface.graph.Adj i j := by
  intro i j hij
  rw [DiscreteConformal.tetrahedronSurface.graph_adj_iff]
  revert i j hij; decide

/-- Stationarity of the unnormalized cotangent Laplacian log-determinant
(`stationary_log_det_cotanLaplacian_complete`) on the regular unit tetrahedron. -/
theorem tetrahedron_stationary_log_det_cotanLaplacian
    (l : ℝ → Sym2 (Fin 4) → ℝ)
    (hl_diff : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges,
      DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, l 0 e = 1) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet
      (cotanLaplacian DiscreteConformal.tetrahedronSurface (l ε)))) 0 0 :=
  stationary_log_det_cotanLaplacian_complete DiscreteConformal.tetrahedronSurface
    tetrahedronSurface_complete l hl_diff
    (isDiscreteMetric_of_eq_on_edges DiscreteConformal.tetrahedronSurface zero_lt_one hl0)
    fun _ hf _ hi ↦
      faceAngleAt_const DiscreteConformal.tetrahedronSurface (l 0) zero_lt_one hl0 hf hi

/-- Stationarity of the area-normalized cotangent Laplacian log-determinant
(`stationary_log_det_normCotanLaplacian_complete`) on the regular unit tetrahedron. -/
theorem tetrahedron_stationary_log_det_normCotanLaplacian
    (l : ℝ → Sym2 (Fin 4) → ℝ)
    (hl_diff : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges,
      DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, l 0 e = 1)
    (harea : deriv (fun ε ↦ totalArea DiscreteConformal.tetrahedronSurface (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet
      (normCotanLaplacian DiscreteConformal.tetrahedronSurface (l ε)))) 0 0 :=
  stationary_log_det_normCotanLaplacian_complete DiscreteConformal.tetrahedronSurface
    tetrahedronSurface_complete l hl_diff
    (isDiscreteMetric_of_eq_on_edges DiscreteConformal.tetrahedronSurface zero_lt_one hl0)
    (fun _ hf _ hi ↦
      faceAngleAt_const DiscreteConformal.tetrahedronSurface (l 0) zero_lt_one hl0 hf hi)
    harea

/-- Opposite-edge perturbation on `Fin 4` assigning `1 + ε` to `s(0, 1)`, `1 - ε` to `s(2, 3)`,
and `1` to the remaining four edges. -/
def tetrahedronOppositeEdgePerturb (ε : ℝ) (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 1) then 1 + ε else if e = s(2, 3) then 1 - ε else 1

/-- Concrete non-constant first-order area-preserving variation on `tetrahedronSurface`
witnessing all hypotheses of `stationary_log_det_normCotanLaplacian_complete` simultaneously
with zero remaining premises. -/
theorem tetrahedron_oppositeEdgePerturb_stationary_normCotanLaplacian :
    deriv (fun ε ↦ tetrahedronOppositeEdgePerturb ε s(0, 1)) 0 = 1 ∧
      deriv (fun ε ↦ totalArea DiscreteConformal.tetrahedronSurface
        (tetrahedronOppositeEdgePerturb ε)) 0 = 0 ∧
      HasDerivAt (fun ε ↦ Real.log (pseudoDet
        (normCotanLaplacian DiscreteConformal.tetrahedronSurface
          (tetrahedronOppositeEdgePerturb ε)))) 0 0 := by
  obtain ⟨hl_diff, hl0, hderiv_e⟩ :=
    edgePerturb_diff_zero_deriv s((0 : Fin 4), 1) s(2, 3)
  let σ : Fin 4 ≃ Fin 4 := ⟨![2, 3, 0, 1], ![2, 3, 0, 1],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have harea : deriv (fun ε ↦ totalArea DiscreteConformal.tetrahedronSurface
      (tetrahedronOppositeEdgePerturb ε)) 0 = 0 :=
    deriv_totalArea_eq_zero_of_even DiscreteConformal.tetrahedronSurface
      tetrahedronOppositeEdgePerturb (fun e _ ↦ hl_diff e) (fun e _ ↦ congrFun hl0 e)
      fun ε ↦
        totalArea_map_equiv DiscreteConformal.tetrahedronSurface σ (by decide) _ _ fun u v ↦ by
          fin_cases u <;> fin_cases v <;> simp [σ, tetrahedronOppositeEdgePerturb, sub_eq_add_neg]
  exact ⟨hderiv_e, harea, tetrahedron_stationary_log_det_normCotanLaplacian
    tetrahedronOppositeEdgePerturb (fun e _ ↦ hl_diff e) (fun e _ ↦ congrFun hl0 e) harea⟩

/-- The 1-skeleton of `DiscreteConformal.csaszarTorus` is the complete graph `K_7`. -/
theorem csaszarTorus_complete :
    ∀ i j : Fin 7, i ≠ j → DiscreteConformal.csaszarTorus.graph.Adj i j := by
  intro i j hij
  rw [DiscreteConformal.csaszarTorus.graph_adj_iff, DiscreteConformal.mem_csaszarTorus_edges_iff]
  exact hij

/-- Combinatorial isomorphism between the 0-indexed face list of Figure `\ref{pyradjazenz}` and
`DiscreteConformal.csaszarTorus.faces`. -/
theorem csaszarTorus_fig1_faces_equiv :
    ∃ σ : Fin 7 ≃ Fin 7,
      ({{0, 3, 5}, {0, 1, 5}, {1, 2, 5}, {0, 2, 3}, {2, 3, 4}, {2, 4, 5}, {4, 5, 6},
        {3, 5, 6}, {1, 3, 6}, {1, 3, 4}, {0, 1, 4}, {1, 2, 6}, {0, 2, 6}, {0, 4, 6}} :
          Finset (Finset (Fin 7))).image (Finset.image σ) =
        DiscreteConformal.csaszarTorus.faces := by
  let σ : Fin 7 ≃ Fin 7 :=
    ⟨![0, 1, 6, 4, 3, 5, 2], ![0, 1, 6, 4, 3, 5, 2],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  refine ⟨σ, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun f hf ↦ ?_) ?_⟩
  · have hmem : ∀ (k : Fin 7) (b : Bool),
        (∀ x : Fin 7, x ∈ f.image σ ↔ x ∈ if b then ({k, k + 1, k + 3} : Finset (Fin 7))
          else ({k, k + 1, k + 5} : Finset (Fin 7))) →
        f.image σ ∈ DiscreteConformal.csaszarTorus.faces := fun k b h ↦ by
      rw [Finset.ext h]
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
      cases b <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem 4 true fun x ↦ by fin_cases x <;> decide
    · exact hmem 0 false fun x ↦ by fin_cases x <;> decide
    · exact hmem 5 true fun x ↦ by fin_cases x <;> decide
    · exact hmem 6 false fun x ↦ by fin_cases x <;> decide
    · exact hmem 3 true fun x ↦ by fin_cases x <;> decide
    · exact hmem 5 false fun x ↦ by fin_cases x <;> decide
    · exact hmem 2 true fun x ↦ by fin_cases x <;> decide
    · exact hmem 4 false fun x ↦ by fin_cases x <;> decide
    · exact hmem 1 true fun x ↦ by fin_cases x <;> decide
    · exact hmem 3 false fun x ↦ by fin_cases x <;> decide
    · exact hmem 0 true fun x ↦ by fin_cases x <;> decide
    · exact hmem 1 false fun x ↦ by fin_cases x <;> decide
    · exact hmem 6 true fun x ↦ by fin_cases x <;> decide
    · exact hmem 2 false fun x ↦ by fin_cases x <;> decide
  · rw [DiscreteConformal.csaszarTorus_card_faces,
      Finset.card_image_of_injective _ (Finset.image_injective σ.injective)]
    exact le_of_eq (by decide)

/-- Stationarity of the unnormalized cotangent Laplacian log-determinant
(`stationary_log_det_cotanLaplacian_complete`) on the Császár 7-point torus
`DiscreteConformal.csaszarTorus`. -/
theorem csaszarTorus_stationary_log_det_cotanLaplacian
    (l : ℝ → Sym2 (Fin 7) → ℝ)
    (hl_diff : ∀ e ∈ DiscreteConformal.csaszarTorus.edges,
      DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ DiscreteConformal.csaszarTorus.edges, l 0 e = 1) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet
      (cotanLaplacian DiscreteConformal.csaszarTorus (l ε)))) 0 0 :=
  stationary_log_det_cotanLaplacian_complete DiscreteConformal.csaszarTorus
    csaszarTorus_complete l hl_diff
    (isDiscreteMetric_of_eq_on_edges DiscreteConformal.csaszarTorus zero_lt_one hl0)
    fun _ hf _ hi ↦
      faceAngleAt_const DiscreteConformal.csaszarTorus (l 0) zero_lt_one hl0 hf hi

/-- Stationarity of the area-normalized cotangent Laplacian log-determinant
(`stationary_log_det_normCotanLaplacian_complete`) on the Császár 7-point torus
`DiscreteConformal.csaszarTorus`. -/
theorem csaszarTorus_stationary_log_det_normCotanLaplacian
    (l : ℝ → Sym2 (Fin 7) → ℝ)
    (hl_diff : ∀ e ∈ DiscreteConformal.csaszarTorus.edges,
      DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ DiscreteConformal.csaszarTorus.edges, l 0 e = 1)
    (harea : deriv (fun ε ↦ totalArea DiscreteConformal.csaszarTorus (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet
      (normCotanLaplacian DiscreteConformal.csaszarTorus (l ε)))) 0 0 :=
  stationary_log_det_normCotanLaplacian_complete DiscreteConformal.csaszarTorus
    csaszarTorus_complete l hl_diff
    (isDiscreteMetric_of_eq_on_edges DiscreteConformal.csaszarTorus zero_lt_one hl0)
    (fun _ hf _ hi ↦
      faceAngleAt_const DiscreteConformal.csaszarTorus (l 0) zero_lt_one hl0 hf hi)
    harea

end CompleteTriangulations

end Papers.arxiv_2312_01782
