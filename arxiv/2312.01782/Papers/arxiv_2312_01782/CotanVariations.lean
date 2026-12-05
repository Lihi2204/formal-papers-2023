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

public import Papers.arxiv_2312_01782.CotanLaplacian

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# First-Order Variations of Cotangent Weights, Local Areas, and Cotangent Laplacians

Variational differentiability of cotangent weights, face and local vertex areas, and unnormalized
and area-normalized cotangent Laplacians, equilateral local-area constancy on regular triangulated
surfaces, and first-variation trace and off-diagonal vanishing identities at equilateral metrics
(Section 5, `(5.1)`--`(5.8)` / `\eqref{tsum0}`--`\eqref{offdiagonal2}`) for Paul Hafemann and
Boris Vertman, *Extremals of determinants for Laplacians on discrete surfaces*
(`arXiv:2312.01782`).

## Main declarations

* `differentiableAt_cotWeight`, `differentiableAt_faceArea`, `differentiableAt_localArea`,
  `differentiableAt_cotanLaplacian`, `differentiableAt_normCotanLaplacian`
* `sum_edges_deriv_cotWeight_eq_zero`, `sum_entry_deriv_cotanLaplacian_diag_eq_zero`,
  `sum_entry_deriv_cotanLaplacian_offDiag_eq_zero`
* `localArea_const_eq_of_all_angles_eq_pi_div_three`,
  `sum_entry_deriv_normCotanLaplacian_diag_eq_zero`,
  `sum_entry_deriv_normCotanLaplacian_offDiag_eq_zero`

## Source correspondence (`HafVer-final.tex`)

* Section 5, `(5.1)`--`(5.8)` (`\eqref{tsum0}`--`\eqref{offdiagonal2}`):
  `sum_edges_deriv_cotWeight_eq_zero`, `sum_entry_deriv_cotanLaplacian_diag_eq_zero`,
  `sum_entry_deriv_cotanLaplacian_offDiag_eq_zero`,
  `localArea_const_eq_of_all_angles_eq_pi_div_three`,
  `sum_entry_deriv_normCotanLaplacian_diag_eq_zero`,
  `sum_entry_deriv_normCotanLaplacian_offDiag_eq_zero`.

## Formalization Notes

None for the statements in this module. (Proof-level remark: in Section 5, `\eqref{offdiagonal2}`
omits $A^{-1}$ on the intermediate first sum $-2 \sum_{(i,j) \in E} \dot{w}_{ij}$, which vanishes at
equilateral metrics so the stated identity $\sum_{i \neq j} (\dot{\Delta}')_{ij} = 0$ holds
unchanged.)
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise

/-! ### Variational Differentiability and First-Variation Identities -/

section MatrixDerivHelpers

private lemma hasDerivAt_matrix_of_entry {V : Type*} [Finite V] {M : ℝ → Matrix V V ℝ}
    {M' : Matrix V V ℝ} {t : ℝ}
    (h : ∀ i j : V, HasDerivAt (fun ε ↦ M ε i j) (M' i j) t) : HasDerivAt M M' t := by
  have := Fintype.ofFinite V; exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j

end MatrixDerivHelpers

section VariationalIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma differentiableAt_cot_triAngle_face (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀))
    {i j k : V} (hf : ({i, j, k} : Finset V) ∈ T.faces)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    DifferentiableAt ℝ
      (fun ε ↦ Real.cot (triAngle (l ε s(i, j)) (l ε s(i, k)) (l ε s(j, k)))) ε₀ := by
  obtain ⟨p12, p13, p23, t1, t2, t3⟩ := face_metric_triple' T hl0 hf hij hik hjk
  exact differentiableAt_cot_triAngle
    (hl_diff _ (T.edge_mem_of_face _ hf i (by simp) j (by simp) hij))
    (hl_diff _ (T.edge_mem_of_face _ hf i (by simp) k (by simp) hik))
    (hl_diff _ (T.edge_mem_of_face _ hf j (by simp) k (by simp) hjk)) p12 p13 p23 t1 t2 t3

private lemma deriv_cot_triAngle_face (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    {i j k : V} (hf : ({i, j, k} : Finset V) ∈ T.faces)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpi : triAngle (l 0 s(i, j)) (l 0 s(i, k)) (l 0 s(j, k)) = Real.pi / 3) :
    deriv (fun ε ↦ Real.cot (triAngle (l ε s(i, j)) (l ε s(i, k)) (l ε s(j, k)))) 0 =
      -(4 / 3 : ℝ) * deriv (fun ε ↦ triAngle (l ε s(i, j)) (l ε s(i, k)) (l ε s(j, k))) 0 := by
  obtain ⟨p12, p13, p23, t1, t2, t3⟩ := face_metric_triple' T hl0 hf hij hik hjk
  exact deriv_cot_triAngle_eq
    (hl_diff _ (T.edge_mem_of_face _ hf i (by simp) j (by simp) hij))
    (hl_diff _ (T.edge_mem_of_face _ hf i (by simp) k (by simp) hik))
    (hl_diff _ (T.edge_mem_of_face _ hf j (by simp) k (by simp) hjk)) p12 p13 p23 t1 t2 t3 hpi

/-- Differentiability of `cotWeight T (l ε) i j` at `ε₀` when `l` is differentiable on edges and
`IsDiscreteMetric T (l ε₀)`. -/
theorem differentiableAt_cotWeight (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀)) (i j : V) :
    DifferentiableAt ℝ (fun ε ↦ cotWeight T (l ε) i j) ε₀ := by
  by_cases hij : s(i, j) ∈ T.edges
  · simp only [cotWeight_def, hij, ↓reduceIte]
    refine DifferentiableAt.fun_sum fun k hk ↦ ?_
    rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion] at hk
    obtain ⟨f, hf_inc, hkf⟩ := hk
    rcases (T.mem_incidentFaces_iff s(i, j) f).mp hf_inc with ⟨hf, hsub⟩
    exact differentiableAt_cot_triAngle_face T l hl_diff hl0
      ((triple_eq_of_mem T hf (hsub i (Sym2.mem_mk_left i j)) (hsub j (Sym2.mem_mk_right i j))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkf)) (T.ne_of_mem_edges hij)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkf)).symm
        (Finset.ne_of_mem_erase hkf).symm) ▸ hf)
      (T.ne_of_mem_edges hij) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkf)).symm
      (Finset.ne_of_mem_erase hkf).symm
  · simp only [cotWeight_def, hij, ↓reduceIte]; exact differentiableAt_const 0

/-- Differentiability of `faceArea T (l ε) f` at `ε₀` when `l` is differentiable on edges and
`IsDiscreteMetric T (l ε₀)`. -/
lemma differentiableAt_faceArea (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀)) (f : Finset V) :
    DifferentiableAt ℝ (fun ε ↦ faceArea T (l ε) f) ε₀ := by
  by_cases hf : f ∈ T.faces
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
    obtain ⟨p1, p2, p3, t1, t2, t3⟩ := face_metric_triple T hl0 hf hab hac hbc
    exact (differentiableAt_triArea
      (hl_diff _ (T.edge_mem_of_face {a, b, c} hf a (by simp) b (by simp) hab))
      (hl_diff _ (T.edge_mem_of_face {a, b, c} hf b (by simp) c (by simp) hbc))
      (hl_diff _ (T.edge_mem_of_face {a, b, c} hf c (by simp) a (by simp) hac.symm))
      p1 p2 p3 t1 t2 t3).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ faceArea_triple T (l ε) hf hab hbc hac)
  · simp only [faceArea_def, hf, ↓reduceDIte]; exact differentiableAt_const 0

/-- Differentiability of `localArea T (l ε) i` at `ε₀` when `l` is differentiable on edges and
`IsDiscreteMetric T (l ε₀)`. -/
theorem differentiableAt_localArea (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀)) (i : V) :
    DifferentiableAt ℝ (fun ε ↦ localArea T (l ε) i) ε₀ := by
  simp only [localArea_def]
  exact (DifferentiableAt.fun_sum fun f _ ↦ differentiableAt_faceArea T l hl_diff hl0 f).const_mul _

private lemma differentiableAt_cotanLaplacian_apply
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀)) (i j : V) :
    DifferentiableAt ℝ (fun ε ↦ cotanLaplacian T (l ε) i j) ε₀ := by
  simp only [cotanLaplacian_apply]
  split_ifs
  · exact DifferentiableAt.fun_sum fun k _ ↦ differentiableAt_cotWeight T l hl_diff hl0 i k
  · exact (differentiableAt_cotWeight T l hl_diff hl0 i j).neg

private lemma differentiableAt_normCotanLaplacian_apply
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀)) (i j : V) :
    DifferentiableAt ℝ (fun ε ↦ normCotanLaplacian T (l ε) i j) ε₀ := by
  simp only [normCotanLaplacian_apply]
  exact ((differentiableAt_localArea T l hl_diff hl0 i).fun_inv
    (localArea_pos T hl0 i).ne').fun_mul
    (differentiableAt_cotanLaplacian_apply T l hl_diff hl0 i j)

/-- Differentiability of `cotanLaplacian T (l ε)` at `ε₀` when `l` is differentiable on edges and
`IsDiscreteMetric T (l ε₀)`. -/
theorem differentiableAt_cotanLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀)) :
    DifferentiableAt ℝ (fun ε ↦ cotanLaplacian T (l ε)) ε₀ :=
  (hasDerivAt_matrix_of_entry fun i j ↦
    (differentiableAt_cotanLaplacian_apply T l hl_diff hl0 i j).hasDerivAt).differentiableAt

/-- Differentiability of `normCotanLaplacian T (l ε)` at `ε₀` when `l` is differentiable on
edges and `IsDiscreteMetric T (l ε₀)`. -/
theorem differentiableAt_normCotanLaplacian (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ) {ε₀ : ℝ}
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) ε₀)
    (hl0 : IsDiscreteMetric T (l ε₀)) :
    DifferentiableAt ℝ (fun ε ↦ normCotanLaplacian T (l ε)) ε₀ :=
  (hasDerivAt_matrix_of_entry fun i j ↦
    (differentiableAt_normCotanLaplacian_apply T l hl_diff hl0 i j).hasDerivAt).differentiableAt

private lemma sum_face_deriv_faceAngleAt_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0)) {f : Finset V} (hf : f ∈ T.faces) :
    ∑ v ∈ f, deriv (fun ε ↦ faceAngleAt T (l ε) f v) 0 = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
  obtain ⟨p1, p2, p3, t1, t2, t3⟩ := face_metric_triple T hl0 hf hab hac hbc
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton,
    show (fun ε ↦ faceAngleAt T (l ε) {a, b, c} a) =
      fun ε ↦ triAngle (l ε s(b, c)) (l ε s(c, a)) (l ε s(a, b)) from
      funext fun ε ↦ (faceAngleAt_triple_cyclic T (l ε) hf hab hac hbc).1,
    show (fun ε ↦ faceAngleAt T (l ε) {a, b, c} b) =
      fun ε ↦ triAngle (l ε s(c, a)) (l ε s(a, b)) (l ε s(b, c)) from
      funext fun ε ↦ (faceAngleAt_triple_cyclic T (l ε) hf hab hac hbc).2.1,
    show (fun ε ↦ faceAngleAt T (l ε) {a, b, c} c) =
      fun ε ↦ triAngle (l ε s(a, b)) (l ε s(b, c)) (l ε s(c, a)) from
      funext fun ε ↦ (faceAngleAt_triple_cyclic T (l ε) hf hab hac hbc).2.2, ← add_assoc]
  exact deriv_triAngle_add_eq_zero
    (hl_diff _ (T.edge_mem_of_face {a, b, c} hf b (by simp) c (by simp) hbc))
    (hl_diff _ (T.edge_mem_of_face {a, b, c} hf c (by simp) a (by simp) hac.symm))
    (hl_diff _ (T.edge_mem_of_face {a, b, c} hf a (by simp) b (by simp) hab)) p2 p3 p1 t2 t3 t1

omit [Fintype V] in
private lemma sum_triple_ite_not_mem (g : V → ℝ) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ v ∈ ({a, b, c} : Finset V), if v ∈ s(a, b) then 0 else g v) = g c ∧
      (∑ v ∈ ({a, b, c} : Finset V), if v ∈ s(b, c) then 0 else g v) = g a ∧
      (∑ v ∈ ({a, b, c} : Finset V), if v ∈ s(c, a) then 0 else g v) = g b := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] <;>
    simp [Sym2.mem_iff, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]

private lemma deriv_cotWeight_eq_neg_four_thirds_sum
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    {i j : V} (hij : s(i, j) ∈ T.edges) :
    deriv (fun ε ↦ cotWeight T (l ε) i j) 0 =
      -(4 / 3 : ℝ) * ∑ f ∈ T.incidentFaces s(i, j),
        ∑ v ∈ f, if v ∈ s(i, j) then 0 else deriv (fun ε ↦ faceAngleAt T (l ε) f v) 0 := by
  obtain ⟨k, m, hkm, hki, hkj, hmi, hmj, hfk, hfm, huniq⟩ := T.exists_opposite_vertices hij
  have hij_ne : i ≠ j := T.ne_of_mem_edges hij
  have hinc : T.incidentFaces s(i, j) = {{i, j, k}, {i, j, m}} := by
    ext f; simp only [DiscreteConformal.TriangulatedSurface.mem_incidentFaces_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hf, hs⟩ ↦ huniq f hf (hs i (Sym2.mem_mk_left i j))
      (hs j (Sym2.mem_mk_right i j)), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hfk, fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩
    · exact ⟨hfm, fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩
  have hne_faces : ({i, j, k} : Finset V) ≠ {i, j, m} := fun h ↦ by
    have hk_in : k ∈ ({i, j, m} : Finset V) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with rfl | rfl | rfl <;> contradiction
  have hang_opp : ∀ v : V, v ≠ i → v ≠ j → ({i, j, v} : Finset V) ∈ T.faces →
      (fun ε ↦ faceAngleAt T (l ε) {i, j, v} v) =
        fun ε ↦ triAngle (l ε s(i, j)) (l ε s(i, v)) (l ε s(j, v)) := fun v hvi hvj hfv ↦ by
    have hfeq : ({i, j, v} : Finset V) = {v, i, j} := by ext x; simp; tauto
    exact funext fun ε ↦ by
      rw [hfeq, faceAngleAt_triple T (l ε) (hfeq ▸ hfv) hvi hvj hij_ne,
        @Sym2.eq_swap _ v i, @Sym2.eq_swap _ v j]
  have hpi : ∀ v : V, v ≠ i → v ≠ j → ({i, j, v} : Finset V) ∈ T.faces →
      triAngle (l 0 s(i, j)) (l 0 s(i, v)) (l 0 s(j, v)) = Real.pi / 3 := fun v hvi hvj hfv ↦
    congrFun (hang_opp v hvi hvj hfv) 0 ▸ hang {i, j, v} hfv v (by simp)
  rw [hinc, Finset.sum_pair hne_faces,
    (sum_triple_ite_not_mem (fun v ↦ deriv (fun ε ↦ faceAngleAt T (l ε) {i, j, k} v) 0)
      hij_ne hki.symm hkj.symm).1,
    (sum_triple_ite_not_mem (fun v ↦ deriv (fun ε ↦ faceAngleAt T (l ε) {i, j, m} v) 0)
      hij_ne hmi.symm hmj.symm).1,
    (((differentiableAt_cot_triAngle_face T l hl_diff hl0 hfk hij_ne hki.symm
      hkj.symm).hasDerivAt.fun_add
      (differentiableAt_cot_triAngle_face T l hl_diff hl0 hfm hij_ne hmi.symm
      hmj.symm).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦
        cotWeight_eq_add_of_oppositeVerts T (l ε) hij hkm hfk hfm)).deriv,
    deriv_cot_triAngle_face T l hl_diff hl0 hfk hij_ne hki.symm hkj.symm (hpi k hki hkj hfk),
    deriv_cot_triAngle_face T l hl_diff hl0 hfm hij_ne hmi.symm hmj.symm (hpi m hmi hmj hfm),
    hang_opp k hki hkj hfk, hang_opp m hmi hmj hfm]; ring

private lemma sum_edges_in_face_opp_deriv_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0)) {f : Finset V} (hf : f ∈ T.faces) :
    ∑ e ∈ T.edges.filter (fun e ↦ ∀ u ∈ e, u ∈ f),
      ∑ v ∈ f, (if v ∈ e then 0 else deriv (fun ε ↦ faceAngleAt T (l ε) f v) 0) = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
  have hset : T.edges.filter (fun e ↦ ∀ u ∈ e, u ∈ ({a, b, c} : Finset V)) =
      {s(a, b), s(b, c), s(c, a)} := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hsub⟩
        have hx : x = a ∨ x = b ∨ x = c := by simpa using hsub x (Sym2.mem_mk_left x y)
        have hy : y = a ∨ y = b ∨ y = c := by simpa using hsub y (Sym2.mem_mk_right x y)
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first | exact absurd rfl (T.ne_of_mem_edges he) | exact Or.inl rfl |
          exact Or.inl Sym2.eq_swap | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inl Sym2.eq_swap) | exact Or.inr (Or.inr rfl) |
          exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (he | he | he) <;> rw [he]
        · exact ⟨T.edge_mem_of_face _ hf a (by simp) b (by simp) hab,
            fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp⟩
        · exact ⟨T.edge_mem_of_face _ hf b (by simp) c (by simp) hbc,
            fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp⟩
        · exact ⟨T.edge_mem_of_face _ hf c (by simp) a (by simp) hac.symm,
            fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp⟩
  have hne3 : s(b, c) ≠ s(c, a) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hbc h1; exact hab h1.symm]
  have hm1 : s(a, b) ∉ ({s(b, c), s(c, a)} : Finset (Sym2 V)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact hab h1 | exact hac h1 | exact hbc h2
  obtain ⟨hs1, hs2, hs3⟩ := sum_triple_ite_not_mem
    (fun v ↦ deriv (fun ε ↦ faceAngleAt T (l ε) {a, b, c} v) 0) hab hac hbc
  have hface_zero := sum_face_deriv_faceAngleAt_eq_zero T l hl_diff hl0 hf
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at hface_zero
  rw [hset, Finset.sum_insert hm1, Finset.sum_insert (Finset.notMem_singleton.mpr hne3),
    Finset.sum_singleton, hs1, hs2, hs3]; linarith

/-- Sum of the first-order variations of the cotangent edge weights over all edges vanishes at an
equilateral discrete metric: $\sum_{e \in E} \dot{w}_e = 0$. -/
theorem sum_edges_deriv_cotWeight_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    ∑ e ∈ T.edges,
      Sym2.lift ⟨fun i j ↦ deriv (fun ε ↦ cotWeight T (l ε) i j) 0,
        fun i j ↦ by simp_rw [cotWeight_symm]⟩ e = 0 := by
  let g : Sym2 V → Finset V → ℝ := fun e f ↦
    ∑ v ∈ f, if v ∈ e then 0 else deriv (fun ε ↦ faceAngleAt T (l ε) f v) 0
  have hdouble : -(3 / 4 : ℝ) * ∑ e ∈ T.edges, Sym2.lift
      ⟨fun i j ↦ deriv (fun ε ↦ cotWeight T (l ε) i j) 0,
        fun i j ↦ by simp_rw [cotWeight_symm]⟩ e = 0 := by
    rw [Finset.mul_sum, show ∑ e ∈ T.edges, -(3 / 4 : ℝ) * Sym2.lift
        ⟨fun i j ↦ deriv (fun ε ↦ cotWeight T (l ε) i j) 0,
          fun i j ↦ by simp_rw [cotWeight_symm]⟩ e =
        ∑ e ∈ T.edges, ∑ f ∈ T.faces, if ∀ u ∈ e, u ∈ f then g e f else 0 from
      Finset.sum_congr rfl fun e he ↦ by
        induction e using Sym2.ind with
        | _ i j =>
          rw [Sym2.lift_mk, ← Finset.sum_filter, ← T.incidentFaces_def s(i, j)]
          have hd := deriv_cotWeight_eq_neg_four_thirds_sum T l hl_diff hl0 hang he
          change -(3 / 4 : ℝ) * deriv (fun ε ↦ cotWeight T (l ε) i j) 0 =
            ∑ f ∈ T.incidentFaces s(i, j), g s(i, j) f; linarith, Finset.sum_comm]
    exact Finset.sum_eq_zero fun f hf ↦ by
      rw [← Finset.sum_filter]; exact sum_edges_in_face_opp_deriv_eq_zero T l hl_diff hl0 hf
  linarith

private lemma sum_pairs_eq_two_mul_sum_edges (T : DiscreteConformal.TriangulatedSurface V)
    (F : V → V → ℝ) (hsymm : ∀ i j : V, F i j = F j i)
    (hoff : ∀ i j : V, s(i, j) ∉ T.edges → F i j = 0) :
    ∑ i : V, ∑ j : V, F i j = 2 * ∑ e ∈ T.edges, Sym2.lift ⟨F, hsymm⟩ e := by
  rw [show ∑ i : V, ∑ j : V, F i j = ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter
      (fun p : V × V ↦ s(p.1, p.2) ∈ T.edges), F p.1 p.2 from by
      rw [← Finset.sum_product']
      exact (Finset.sum_filter_of_ne fun p _ hne ↦ by_contra fun hn ↦ hne (hoff p.1 p.2 hn)).symm,
    ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter
      (fun p : V × V ↦ s(p.1, p.2) ∈ T.edges)) (t := T.edges)
      (g := fun p : V × V ↦ s(p.1, p.2)) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      (fun p : V × V ↦ F p.1 p.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hset : ((Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter
        (fun p : V × V ↦ s(p.1, p.2) ∈ T.edges)).filter
          (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      refine ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sym2.eq_swap ▸ he, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.sum_pair (fun h ↦ T.ne_of_mem_edges he (Prod.ext_iff.mp h).1),
      Sym2.lift_mk, hsymm b a, two_mul]

private lemma sum_pairs_deriv_cotWeight_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    ∑ i : V, ∑ j : V, deriv (fun ε ↦ cotWeight T (l ε) i j) 0 = 0 := by
  rw [sum_pairs_eq_two_mul_sum_edges T (fun i j ↦ deriv (fun ε ↦ cotWeight T (l ε) i j) 0)
      (fun i j ↦ by simp_rw [cotWeight_symm])
      (fun i j hij ↦ by simp [cotWeight_eq_zero_of_notMem T _ hij]),
    sum_edges_deriv_cotWeight_eq_zero T l hl_diff hl0 hang, mul_zero]

/-- The trace of the first variation of `cotanLaplacian` vanishes at an equilateral discrete
metric: $\mathrm{Tr}\,\dot{\Delta}_{\mathrm{cot}} = 0$. -/
theorem sum_entry_deriv_cotanLaplacian_diag_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    ∑ i : V, deriv (fun ε ↦ cotanLaplacian T (l ε) i i) 0 = 0 := by
  rw [show ∑ i : V, deriv (fun ε ↦ cotanLaplacian T (l ε) i i) 0 =
      ∑ i : V, ∑ j : V, deriv (fun ε ↦ cotWeight T (l ε) i j) 0 from
    Finset.sum_congr rfl fun i _ ↦ ((HasDerivAt.fun_sum fun j _ ↦
      (differentiableAt_cotWeight T l hl_diff hl0 i j).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ cotanLaplacian_apply_diag T (l ε) i)).deriv]
  exact sum_pairs_deriv_cotWeight_eq_zero T l hl_diff hl0 hang

/-- The sum of all off-diagonal entries of the first variation of `cotanLaplacian` vanishes at an
equilateral discrete metric: $\sum_{i \neq j} (\dot{\Delta}_{\mathrm{cot}})_{ij} = 0$. -/
theorem sum_entry_deriv_cotanLaplacian_offDiag_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    ∑ i : V, ∑ j ∈ Finset.univ.erase i, deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0 = 0 := by
  rw [show ∑ i : V, ∑ j ∈ Finset.univ.erase i, deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0 =
      -∑ i : V, ∑ j : V, deriv (fun ε ↦ cotWeight T (l ε) i j) 0 from by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ∑ j ∈ Finset.univ.erase i, deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0 =
        ∑ j ∈ Finset.univ.erase i, -deriv (fun ε ↦ cotWeight T (l ε) i j) 0 from
      Finset.sum_congr rfl fun j hj ↦
        ((differentiableAt_cotWeight T l hl_diff hl0 i j).hasDerivAt.fun_neg.congr_of_eventuallyEq
          (Eventually.of_forall fun ε ↦
            cotanLaplacian_apply_offDiag T (l ε) (Finset.mem_erase.mp hj).1.symm)).deriv,
      ← Finset.sum_erase_add (Finset.univ : Finset V)
        (fun j ↦ deriv (fun ε ↦ cotWeight T (l ε) i j) 0) (Finset.mem_univ i)]
    simp [Finset.sum_neg_distrib],
    sum_pairs_deriv_cotWeight_eq_zero T l hl_diff hl0 hang, neg_zero]

/-- Constancy of local vertex areas at an equilateral discrete metric on a regular closed
triangulated surface. -/
theorem localArea_const_eq_of_all_angles_eq_pi_div_three
    (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (hl : IsDiscreteMetric T l)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {d : ℕ} (hdeg : ∀ i : V, T.graph.degree i = d) :
    ∃ A > 0, ∀ i : V, localArea T l i = A := by
  obtain ⟨l₀, hl₀_pos, hl₀_eq⟩ := eq_const_of_all_angles_eq_pi_div_three T l hl hang
  have hlocal : ∀ i : V, localArea T l i = (d : ℝ) * (Real.sqrt 3 / 12 * l₀ ^ 2) := fun i ↦ by
    rw [localArea_def, Finset.sum_congr rfl fun f hf ↦ show faceArea T l f =
        Real.sqrt 3 / 4 * l₀ ^ 2 from by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
        Finset.card_eq_three.mp (T.face_card f ((T.mem_facesAt_iff i f).mp hf).1)
      have hf' := ((T.mem_facesAt_iff i {a, b, c}).mp hf).1
      rw [faceArea_triple T l hf' hab hbc hac,
        hl₀_eq _ (T.edge_mem_of_face _ hf' a (by simp) b (by simp) hab),
        hl₀_eq _ (T.edge_mem_of_face _ hf' b (by simp) c (by simp) hbc),
        hl₀_eq _ (T.edge_mem_of_face _ hf' c (by simp) a (by simp) hac.symm),
        triArea_const_eq hl₀_pos.le],
      Finset.sum_const, nsmul_eq_mul, T.facesAt_card_eq_degree i, hdeg i]; ring
  obtain ⟨v₀⟩ := T.nonempty
  exact ⟨(d : ℝ) * (Real.sqrt 3 / 12 * l₀ ^ 2), hlocal v₀ ▸ localArea_pos T hl v₀, hlocal⟩

private lemma cotanLaplacian_diag_const_of_all_angles_eq_pi_div_three
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {d : ℕ} (hdeg : ∀ i : V, T.graph.degree i = d) (i : V) :
    cotanLaplacian T l i i = (d : ℝ) * (2 / Real.sqrt 3) := by
  rw [cotanLaplacian_apply_diag,
    show ∑ k : V, cotWeight T l i k = ∑ k ∈ T.graph.neighborFinset i, cotWeight T l i k from
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ cotWeight_eq_zero_of_notMem T l
        ((T.graph_adj_iff i k).not.mp ((SimpleGraph.mem_neighborFinset _ _ _).not.mp hk))).symm,
    Finset.sum_congr rfl fun k hk ↦ cotWeight_eq_of_all_angles_eq_pi_div_three T l hang
      ((T.graph_adj_iff i k).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hk)),
    Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hdeg i, nsmul_eq_mul]

private lemma sum_deriv_localArea_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0) :
    ∑ i : V, deriv (fun ε ↦ localArea T (l ε) i) 0 = 0 := by
  rw [← ((HasDerivAt.fun_sum fun i _ ↦
    (differentiableAt_localArea T l hl_diff hl0 i).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ (sum_localArea_eq_totalArea T (l ε)).symm)).deriv, harea]

private lemma deriv_normCotanLaplacian_entry_eq
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    {A : ℝ} (hA : ∀ v : V, localArea T (l 0) v = A) (i j : V) :
    deriv (fun ε ↦ normCotanLaplacian T (l ε) i j) 0 =
      -(deriv (fun ε ↦ localArea T (l ε) i) 0) / A ^ 2 * cotanLaplacian T (l 0) i j +
        A⁻¹ * deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0 := by
  have hdiff_cot := differentiableAt_cotanLaplacian_apply T l hl_diff hl0
  simp_rw [normCotanLaplacian_apply]
  rw [(((differentiableAt_localArea T l hl_diff hl0 i).hasDerivAt.fun_inv
    (localArea_pos T hl0 i).ne').fun_mul (hdiff_cot i j).hasDerivAt).deriv, hA i]

/-- The trace of the first variation of the area-normalized cotangent Laplacian
`normCotanLaplacian` vanishes at an equilateral discrete metric on a regular closed triangulated
surface under area-preserving variations: $\mathrm{Tr}\,\dot{\Delta}'_{\mathrm{cot}} = 0$. -/
theorem sum_entry_deriv_normCotanLaplacian_diag_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V)
    {d : ℕ} (hdeg : ∀ i : V, T.graph.degree i = d)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0) :
    ∑ i : V, deriv (fun ε ↦ normCotanLaplacian T (l ε) i i) 0 = 0 := by
  obtain ⟨A, _, hA_eq⟩ :=
    localArea_const_eq_of_all_angles_eq_pi_div_three T (l 0) hl0 hang hdeg
  rw [Finset.sum_congr rfl fun i _ ↦ show
      deriv (fun ε ↦ normCotanLaplacian T (l ε) i i) 0 =
        -(deriv (fun ε ↦ localArea T (l ε) i) 0) * ((d : ℝ) * (2 / Real.sqrt 3) / A ^ 2) +
          A⁻¹ * deriv (fun ε ↦ cotanLaplacian T (l ε) i i) 0 from by
      rw [deriv_normCotanLaplacian_entry_eq T l hl_diff hl0 hA_eq i i,
        cotanLaplacian_diag_const_of_all_angles_eq_pi_div_three T (l 0) hang hdeg i]; ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_neg_distrib,
    sum_deriv_localArea_eq_zero T l hl_diff hl0 harea, neg_zero, zero_mul,
    sum_entry_deriv_cotanLaplacian_diag_eq_zero T l hl_diff hl0 hang, mul_zero, add_zero]

/-- The sum of all off-diagonal entries of the first variation of the area-normalized cotangent
Laplacian `normCotanLaplacian` vanishes at an equilateral discrete metric on a regular closed
triangulated surface under area-preserving variations:
$\sum_{i \neq j} (\dot{\Delta}'_{\mathrm{cot}})_{ij} = 0$. -/
theorem sum_entry_deriv_normCotanLaplacian_offDiag_eq_zero
    (T : DiscreteConformal.TriangulatedSurface V)
    {d : ℕ} (hdeg : ∀ i : V, T.graph.degree i = d)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0) :
    ∑ i : V, ∑ j ∈ Finset.univ.erase i,
      deriv (fun ε ↦ normCotanLaplacian T (l ε) i j) 0 = 0 := by
  obtain ⟨A, _, hA_eq⟩ :=
    localArea_const_eq_of_all_angles_eq_pi_div_three T (l 0) hl0 hang hdeg
  have hoff_sum : ∀ i : V, ∑ j ∈ Finset.univ.erase i, cotanLaplacian T (l 0) i j =
      -((d : ℝ) * (2 / Real.sqrt 3)) := fun i ↦ by
    have hrow : ∑ j : V, cotanLaplacian T (l 0) i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (cotanLaplacian_mulVec_one T (l 0)) i
    rw [← Finset.sum_erase_add (Finset.univ : Finset V)
      (fun j ↦ cotanLaplacian T (l 0) i j) (Finset.mem_univ i),
      cotanLaplacian_diag_const_of_all_angles_eq_pi_div_three T (l 0) hang hdeg i] at hrow
    linarith
  rw [Finset.sum_congr rfl fun i _ ↦ show
      (∑ j ∈ Finset.univ.erase i, deriv (fun ε ↦ normCotanLaplacian T (l ε) i j) 0) =
        deriv (fun ε ↦ localArea T (l ε) i) 0 * ((d : ℝ) * (2 / Real.sqrt 3) / A ^ 2) +
          A⁻¹ * ∑ j ∈ Finset.univ.erase i,
            deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0 from by
      rw [Finset.sum_congr rfl fun j _ ↦
        deriv_normCotanLaplacian_entry_eq T l hl_diff hl0 hA_eq i j,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hoff_sum i]; ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_deriv_localArea_eq_zero T l hl_diff hl0 harea, zero_mul,
    sum_entry_deriv_cotanLaplacian_offDiag_eq_zero T l hl_diff hl0 hang, mul_zero, add_zero]

end VariationalIdentities

end Papers.arxiv_2312_01782
