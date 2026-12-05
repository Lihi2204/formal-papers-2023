module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06040.Defs
public import Papers.arxiv_2308_06040.Isomorphisms
public import Papers.arxiv_2308_06040.KroneckerSpectrum

import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.CompleteBipartite
import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.VertexDeletion
import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Cut-Vertex Characterization, Das's Twin-Clique Spectral Theorem, and Double-Star Line Graphs

Formalization of `main.tex` (Sections 1--2) under standard Lean
axioms: `algebraicConnectivity_eq_one_iff_isUniversal_of_isCutVertex` (`thm:cutpoint`),
`laplacian_eigenvalues_add_edges_on_twins`, `charpoly_lapMatrix_add_clique_on_twins`,
`algebraicConnectivity_eq_of_add_edges_on_twins_of_lt` (`thm:das`),
`algebraicConnectivity_lineGraph_eq_one_iff` (`lem:linetree`),
`algebraicConnectivity_betaProd_of_card_le_two`, `algebraicConnectivity_betaProd_eq_zero_iff`,
`algebraicConnectivity_betaProd_le_sub_one_of_not_isStarGraph`,
`algebraicConnectivity_betaProd_eq_star_iff`, `classS_iff_of_isStarGraph`,
`classS_not_isStarGraph_cases`, `algebraicConnectivity_lineGraph_doubleStarPathGraph`,
`algebraicConnectivity_doubleStarPathGraph_lt`, and
`algebraicConnectivity_lineGraph_doubleStarPathGraph_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph PaperLib.SimpleGraph Polynomial
open scoped Matrix InnerProductSpace

/-! ### 1. Kirkland's Cut-Vertex Characterization (`thm:cutpoint`) -/

section Cutpoint

private lemma three_le_card_of_isCutVertex {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨u, w, huv, hwv, -, hall⟩ :=
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  have huw : u ≠ w := by
    rintro rfl; simpa [huv.symm] using hall (Walk.nil : G.Walk u u)
  have hcard : ({u, w, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huw, huv]),
      Finset.card_insert_of_notMem (by simp [hwv]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_univ _

private def starGraphIsoCompleteBipartite {V : Type*} [DecidableEq V] (v : V) :
    starGraph v ≃g completeBipartiteGraph Unit {x : V // x ≠ v} where
  toFun x := if h : x = v then .inl () else .inr ⟨x, h⟩
  invFun := Sum.elim (fun _ ↦ v) Subtype.val
  left_inv x := by by_cases h : x = v <;> simp [h]
  right_inv y := by
    rcases y with ⟨⟩ | ⟨x, hx⟩
    · simp
    · simp [hx]
  map_rel_iff' {x y} := by
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx hy; simp
    · subst hx; simp [hy, Ne.symm]
    · subst hy; simp [hx, Ne.symm]
    · simp [hx, hy]

private lemma cutpoint_rayleigh_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v w : V) (A B : Finset V)
    (hAB_union : A ∪ B = ({v} : Finset V)ᶜ) (hAB_disj : Disjoint A B)
    (hwA : w ∈ A) (hB_ne : B.Nonempty) (hnw : ¬ G.Adj v w)
    (hno_cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : G.algebraicConnectivity < 1 := by
  classical
  have hvA : v ∉ A := fun h ↦
    (Finset.mem_compl.mp (hAB_union ▸ Finset.mem_union_left B h)) (Finset.mem_singleton_self v)
  have hvB : v ∉ B := fun h ↦
    (Finset.mem_compl.mp (hAB_union ▸ Finset.mem_union_right A h)) (Finset.mem_singleton_self v)
  let u : V → ℝ := fun x ↦ if x ∈ A then (B.card : ℝ) else if x ∈ B then -(A.card : ℝ) else 0
  have huA : ∀ x ∈ A, u x = (B.card : ℝ) := fun x hx ↦ by simp [u, hx]
  have huB : ∀ x ∈ B, u x = -(A.card : ℝ) := fun x hx ↦ by
    simp [u, Finset.disjoint_right.mp hAB_disj hx, hx]
  have huv0 : u v = 0 := by simp [u, hvA, hvB]
  have hsplit : ∀ g : V → ℝ, ∑ x : V, g x = g v + ∑ x ∈ A, g x + ∑ x ∈ B, g x := fun g ↦ by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ v), ← Finset.compl_singleton,
      ← hAB_union, Finset.sum_union hAB_disj, add_assoc]
  have hu0 : ∑ x : V, u x = 0 := by
    rw [hsplit u, huv0, zero_add, Finset.sum_congr rfl huA, Finset.sum_congr rfl huB,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hA_sq : ∑ x ∈ A, u x ^ 2 = (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [huA x hx], Finset.sum_const, nsmul_eq_mul]
  have hB_sq : ∑ x ∈ B, u x ^ 2 = (B.card : ℝ) * (A.card : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [huB x hx, neg_sq], Finset.sum_const, nsmul_eq_mul]
  have husq : ∑ x : V, u x ^ 2 =
      (A.card : ℝ) * (B.card : ℝ) ^ 2 + (B.card : ℝ) * (A.card : ℝ) ^ 2 := by
    rw [hsplit (fun x ↦ u x ^ 2), huv0, zero_pow two_ne_zero, zero_add, hA_sq, hB_sq]
  let F : V → V → ℝ := fun x y ↦ if G.Adj x y then (u x - u y) ^ 2 else 0
  have hF_symm : ∀ x y, F x y = F y x := fun x y ↦ by
    by_cases h : G.Adj x y
    · simp only [F, h, h.symm, ↓reduceIte]; ring
    · simp only [F, h, mt Adj.symm h, ↓reduceIte]
  have hite_le : ∀ (p : Prop) [Decidable p] (c : ℝ), 0 ≤ c → (if p then c else 0) ≤ c :=
    fun p _ c hc ↦ by by_cases h : p <;> simp [h, hc]
  have hF_vA : ∑ y ∈ A, F v y ≤ ((A.card : ℝ) - 1) * (B.card : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase A (F v) hwA, show F v w = 0 by simp [F, hnw], zero_add]
    calc ∑ y ∈ A.erase w, F v y ≤ ∑ _y ∈ A.erase w, (B.card : ℝ) ^ 2 :=
          Finset.sum_le_sum fun y hy ↦ by
            simp only [F, huv0, huA y (Finset.mem_of_mem_erase hy), zero_sub, neg_sq]
            exact hite_le _ _ (by positivity)
      _ = ((A.card : ℝ) - 1) * (B.card : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hwA,
            Nat.cast_sub (Finset.card_pos.mpr ⟨w, hwA⟩), Nat.cast_one]
  have hF_vB : ∑ y ∈ B, F v y ≤ (B.card : ℝ) * (A.card : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun y hy ↦ by
      simp only [F, huv0, huB y hy, zero_sub, neg_neg]
      exact hite_le _ _ (by positivity)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hF_tot : ∑ x : V, ∑ y : V, F x y = 2 * ((∑ y ∈ A, F v y) + (∑ y ∈ B, F v y)) := by
    have hzero (X Y : Finset V) (h : ∀ x ∈ X, ∀ y ∈ Y, F x y = 0) :
        ∑ x ∈ X, ∑ y ∈ Y, F x y = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ h x hx y hy
    rw [hsplit (fun x ↦ ∑ y : V, F x y), hsplit (F v), show F v v = 0 by simp [F], zero_add,
      Finset.sum_congr rfl fun x _ ↦ hsplit (F x), Finset.sum_add_distrib, Finset.sum_add_distrib,
      hzero A A (fun x hx y hy ↦ by simp [F, huA x hx, huA y hy]),
      hzero A B (fun x hx y hy ↦ by simp [F, hno_cross x hx y hy]), add_zero, add_zero,
      Finset.sum_congr rfl fun x _ ↦ hsplit (F x), Finset.sum_add_distrib, Finset.sum_add_distrib,
      hzero B A (fun x hx y hy ↦ by rw [hF_symm]; simp [F, hno_cross y hy x hx]),
      hzero B B (fun x hx y hy ↦ by simp [F, huB x hx, huB y hy]), add_zero, add_zero]
    simp_rw [hF_symm _ v]; ring
  have hray := algebraicConnectivity_mul_sum_sq_le G hu0
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hwA⟩)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
  have husq_pos : 0 < ∑ x : V, u x ^ 2 := by rw [husq]; positivity
  have hB_sq_pos : (0 : ℝ) < (B.card : ℝ) ^ 2 := by positivity
  rw [hF_tot] at hray
  exact lt_of_mul_lt_mul_right (by linarith [hray, hF_vA, hF_vB, husq]) husq_pos.le

/-- Kirkland's cut-vertex characterization (`thm:cutpoint`): if a finite graph `G` has a cut
vertex `v`, then `G.algebraicConnectivity = 1` if and only if `v` is universal in `G` (dropping
the redundant `G.Connected` hypothesis, which follows from either side). -/
theorem algebraicConnectivity_eq_one_iff_isUniversal_of_isCutVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) {v : V} (hv : G.IsCutVertex v) :
    G.algebraicConnectivity = 1 ↔ G.IsUniversal v := by
  classical
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_isCutVertex hv
  constructor
  · intro ha; by_contra huv
    simp only [IsUniversal, not_forall] at huv; obtain ⟨w, hwv, hnw⟩ := huv
    let S : Set V := ({v} : Set V)ᶜ
    have hwS : w ∈ S := by simp [S, hwv.symm]
    let A : Finset V :=
      Finset.univ.filter fun x ↦ ∃ hx : x ∈ S, (G.induce S).Reachable ⟨w, hwS⟩ ⟨x, hx⟩
    let B : Finset V := ({v} : Finset V)ᶜ \ A
    have hA_sub : A ⊆ ({v} : Finset V)ᶜ := fun x hx ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; simpa [S] using hx.1
    have hB_ne : B.Nonempty := by
      obtain ⟨u₁, u₂, hu₁, hu₂, -, hall⟩ :=
        SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
      have hu₁S : u₁ ∈ S := by simp [S, hu₁]
      have hu₂S : u₂ ∈ S := by simp [S, hu₂]
      have hnr : ¬ (G.induce S).Reachable ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩ := by
        rintro ⟨q⟩; let f : G.induce S →g G := (Embedding.induce (G := G) S).toHom
        have hmem : v ∈ (q.map f).support := hall (q.map f)
        rw [Walk.support_map f q, List.mem_map] at hmem
        obtain ⟨y, -, hy⟩ := hmem; exact y.2 (by simpa [S, f] using hy)
      by_cases h1 : u₁ ∈ A
      · refine ⟨u₂, Finset.mem_sdiff.mpr ⟨by simp [hu₂], fun h2 ↦ hnr ?_⟩⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.2.symm.trans h2.2
      · exact ⟨u₁, Finset.mem_sdiff.mpr ⟨by simp [hu₁], h1⟩⟩
    have hno_cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hyS : y ∈ S := by simpa [S] using (Finset.mem_sdiff.mp hy).1
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS,
        hx.2.trans (Adj.reachable (show (G.induce S).Adj ⟨x, hx.1⟩ ⟨y, hyS⟩ from hxy))⟩)
    linarith [cutpoint_rayleigh_lt_one G v w A B (Finset.union_sdiff_of_subset hA_sub)
      Finset.disjoint_sdiff (by simp [A, hwS]) hB_ne hnw hno_cross]
  · intro huv
    have hcc : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
      simp [Fintype.card_subtype_compl]
    have hnt : Nontrivial {x : V // x ≠ v} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hstar : (starGraph v).algebraicConnectivity = 1 := by
      rw [(starGraphIsoCompleteBipartite v).algebraicConnectivity_eq,
        algebraicConnectivity_completeBipartiteGraph (by simp [hcc]; omega),
        Fintype.card_unit, Nat.cast_one, hcc]
      exact min_eq_left (by exact_mod_cast (by omega : 1 ≤ Fintype.card V - 1))
    exact le_antisymm (algebraicConnectivity_le_one_of_isCutVertex G hv hcard)
      (hstar ▸ algebraicConnectivity_mono (starGraph_le_iff.mpr huv))

end Cutpoint

/-! ### 2. Das's Twin-Clique Laplacian Spectral Theorem (`thm:das`) -/

section DasTwinTheorem

private lemma lapMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (u : V) :
    (G.lapMatrix ℝ *ᵥ f) u = (G.degree u : ℝ) * f u - ∑ v ∈ G.neighborFinset u, f v := by
  rw [lapMatrix, sub_mulVec, Pi.sub_apply, degMatrix_mulVec_apply, adjMatrix_mulVec_apply]

private lemma charpoly_eq_prod_of_orthonormalBasis' {W ι : Type*} [Fintype W] [DecidableEq W]
    [Fintype ι] (A : Matrix W W ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ W))
    (lam : ι → ℝ) (heig : ∀ i : ι, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) :
    A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) := by
  classical
  let B : Module.Basis ι ℝ (W → ℝ) := b.toBasis.map (WithLp.linearEquiv 2 ℝ (W → ℝ))
  have hmat : LinearMap.toMatrix B B A.toLin' = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, show B j = ⇑(b j) from rfl, heig j,
      show ⇑(b j) = B j from rfl, map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix A.toLin' B, hmat,
    Matrix.charpoly_diagonal]

private lemma disjoint_of_forall_neighborFinset_eq {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {S W : Finset V}
    (hN : ∀ v ∈ S, X.neighborFinset v = W) : Disjoint S W :=
  Finset.disjoint_left.mpr fun v hvS hvW ↦
    X.loopless.irrefl v ((mem_neighborFinset ..).mp (hN v hvS ▸ hvW))

private noncomputable def constUnitVec (α : Type*) [Fintype α] : EuclideanSpace ℝ α :=
  (1 / Real.sqrt (Fintype.card α : ℝ)) • WithLp.toLp 2 (fun _ : α ↦ (1 : ℝ))

private lemma norm_constUnitVec {α : Type*} [Fintype α] (hpos : 0 < Fintype.card α) :
    ‖constUnitVec α‖ = 1 := by
  have hones : ‖WithLp.toLp 2 (fun _ : α ↦ (1 : ℝ))‖ = Real.sqrt (Fintype.card α : ℝ) := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [constUnitVec, norm_smul, Real.norm_of_nonneg (by positivity), hones, one_div,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos))]

private lemma finrank_orth_constUnitVec {α : Type*} [Fintype α] (hpos : 0 < Fintype.card α) :
    Module.finrank ℝ ((ℝ ∙ constUnitVec α)ᗮ) = Fintype.card α - 1 := by
  have hne : constUnitVec α ≠ 0 := fun h ↦ by have := norm_constUnitVec hpos; simp [h] at this
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ constUnitVec α)
  rw [finrank_span_singleton hne, finrank_euclideanSpace] at h1; omega

private lemma inner_constUnitVec_eq_zero_iff {α : Type*} [Fintype α] (hpos : 0 < Fintype.card α)
    (z : EuclideanSpace ℝ α) : ⟪z, constUnitVec α⟫_ℝ = 0 ↔ ∑ a : α, z a = 0 := by
  have hsum : ⟪z, constUnitVec α⟫_ℝ = (1 / Real.sqrt (Fintype.card α : ℝ)) * ∑ a : α, z a := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, constUnitVec, PiLp.smul_apply, smul_eq_mul,
        mul_one]
  rw [hsum, mul_eq_zero]; exact or_iff_right (by positivity)

private lemma lapMatrix_toEuclideanLin_constUnitVec {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    Matrix.toEuclideanLin (G.lapMatrix ℝ) (constUnitVec α) = 0 := by
  apply PiLp.ext; intro a
  have hrow := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) a
  change (G.lapMatrix ℝ *ᵥ ((1 / Real.sqrt (Fintype.card α : ℝ)) • (1 : α → ℝ))) a = 0
  rw [Matrix.mulVec_smul, Pi.smul_apply, hrow, Pi.zero_apply, smul_zero]

private noncomputable def extSub {V : Type*} [DecidableEq V] (S : Finset V) :
    EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun z := WithLp.toLp 2 (fun v : V ↦ if hv : v ∈ S then z ⟨v, hv⟩ else 0)
  map_add' _ _ := by apply PiLp.ext; intro v; by_cases hv : v ∈ S <;> simp [hv]
  map_smul' _ _ := by apply PiLp.ext; intro v; by_cases hv : v ∈ S <;> simp [hv]

private lemma extSub_apply {V : Type*} [DecidableEq V] (S : Finset V)
    (z : EuclideanSpace ℝ S) (v : V) :
    (extSub S z : EuclideanSpace ℝ V) v = if hv : v ∈ S then z ⟨v, hv⟩ else 0 := rfl

private lemma sum_extSub_mul {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (y : V → ℝ) (z : EuclideanSpace ℝ S) :
    ∑ v : V, y v * (extSub S z : EuclideanSpace ℝ V) v = ∑ a : S, y a.1 * z a := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ by simp [extSub_apply, hv])]
  exact (Finset.sum_bij (fun (a : S) _ ↦ a.1) (fun a _ ↦ a.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ ↦ by simp [extSub_apply, a.2])).symm

private lemma inner_extSub {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (z₁ z₂ : EuclideanSpace ℝ S) : ⟪extSub S z₁, extSub S z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact (sum_extSub_mul S (fun v ↦ (extSub S z₂ : EuclideanSpace ℝ V) v) z₁).trans
    (Finset.sum_congr rfl fun a _ ↦ by simp [extSub_apply, a.2, mul_comm])

private lemma lapMatrix_mulVec_extSub_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {S W : Finset V}
    (hN : ∀ v ∈ S, X.neighborFinset v = W) (z : EuclideanSpace ℝ S)
    (hz : ∑ a : S, z a = 0) :
    X.lapMatrix ℝ *ᵥ ⇑(extSub S z) = (W.card : ℝ) • ⇑(extSub S z) := by
  have hDisj : Disjoint S W := disjoint_of_forall_neighborFinset_eq hN
  ext u; rw [lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases huS : u ∈ S
  · have hsum : ∑ v ∈ X.neighborFinset u, (extSub S z : EuclideanSpace ℝ V) v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        simp [extSub_apply, Finset.disjoint_right.mp hDisj ((hN u huS) ▸ hv)]
    rw [← card_neighborFinset_eq_degree, hsum, hN u huS, sub_zero]
  · rw [show (extSub S z : EuclideanSpace ℝ V) u = 0 by simp [extSub_apply, huS],
      mul_zero, zero_sub, mul_zero]
    by_cases huW : u ∈ W
    · have hsub : S ⊆ X.neighborFinset u := fun v hvS ↦ by
        rw [mem_neighborFinset, adj_comm, ← mem_neighborFinset, hN v hvS]; exact huW
      rw [← Finset.sum_subset hsub (fun v _ hvS ↦ by simp [extSub_apply, hvS])]
      have hcongr : ∑ v ∈ S, (extSub S z : EuclideanSpace ℝ V) v = ∑ a : S, z a := by
        have h1 := sum_extSub_mul S 1 z; simp only [Pi.one_apply, one_mul] at h1
        rwa [← Finset.sum_subset (Finset.subset_univ S)
          (fun v _ hv ↦ by simp [extSub_apply, hv])] at h1
      rw [hcongr, hz, neg_zero]
    · have hsum : ∑ v ∈ X.neighborFinset u, (extSub S z : EuclideanSpace ℝ V) v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          by_cases hvS : v ∈ S
          · exfalso; rw [mem_neighborFinset, adj_comm, ← mem_neighborFinset, hN v hvS] at hv
            exact huW hv
          · simp [extSub_apply, hvS]
      rw [hsum, neg_zero]

private lemma lapMatrix_mulVec_add_induce_of_twins {V : Type*} [Fintype V] [DecidableEq V]
    {X Xplus : SimpleGraph V} [DecidableRel X.Adj] [DecidableRel Xplus.Adj]
    {S W : Finset V} (hN : ∀ v ∈ S, X.neighborFinset v = W)
    (hle : X ≤ Xplus) (hsub : ∀ ⦃u v : V⦄, Xplus.Adj u v → ¬ X.Adj u v → u ∈ S ∧ v ∈ S)
    (f : V → ℝ) (u : V) :
    (Xplus.lapMatrix ℝ *ᵥ f) u = (X.lapMatrix ℝ *ᵥ f) u +
      if hu : u ∈ S then
        ((Xplus.induce (S : Set V)).lapMatrix ℝ *ᵥ (fun a : S ↦ f a.1)) ⟨u, hu⟩
      else 0 := by
  have hDisj : Disjoint S W := disjoint_of_forall_neighborFinset_eq hN
  rw [lapMatrix_mulVec_apply, lapMatrix_mulVec_apply]
  by_cases hu : u ∈ S
  · simp only [hu, ↓reduceDIte, lapMatrix_mulVec_apply]
    let H := Xplus.induce (S : Set V)
    let N_H : Finset V := (H.neighborFinset ⟨u, hu⟩).map (Function.Embedding.subtype _)
    have hN_union : Xplus.neighborFinset u = X.neighborFinset u ∪ N_H := by
      ext v; simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, induce_adj, N_H, H]
      constructor
      · intro huv; by_cases hX : X.Adj u v
        · exact Or.inl hX
        · exact Or.inr ⟨v, (hsub huv hX).2, huv, rfl⟩
      · rintro (hX | ⟨w, _, hw, rfl⟩)
        · exact hle hX
        · exact hw
    have hN_disj : Disjoint (X.neighborFinset u) N_H := by
      rw [hN u hu]; refine Finset.disjoint_left.mpr fun v hvW hvH ↦ ?_
      rcases Finset.mem_map.mp hvH with ⟨⟨w, hwS⟩, -, rfl⟩
      exact Finset.disjoint_right.mp hDisj hvW hwS
    have hdeg_plus : Xplus.degree u = X.degree u + H.degree ⟨u, hu⟩ := by
      rw [← card_neighborFinset_eq_degree, hN_union, Finset.card_union_of_disjoint hN_disj,
        card_neighborFinset_eq_degree, Finset.card_map, card_neighborFinset_eq_degree]
    have hsum_plus : ∑ v ∈ Xplus.neighborFinset u, f v =
        (∑ v ∈ X.neighborFinset u, f v) + ∑ b ∈ H.neighborFinset ⟨u, hu⟩, f b.1 := by
      rw [hN_union, Finset.sum_union hN_disj, Finset.sum_map]; rfl
    rw [hdeg_plus, Nat.cast_add, hsum_plus]; ring
  · simp only [hu, ↓reduceDIte, add_zero]
    have hN_eq : Xplus.neighborFinset u = X.neighborFinset u := by
      ext v; simp only [mem_neighborFinset]
      exact ⟨fun huv ↦ by by_contra hX; exact hu (hsub huv hX).1, fun hX ↦ hle hX⟩
    rw [← card_neighborFinset_eq_degree, hN_eq, card_neighborFinset_eq_degree]

private lemma lapMatrix_mulVec_eq_of_const_on {V : Type*} [Fintype V] [DecidableEq V]
    {X Xplus : SimpleGraph V} [DecidableRel X.Adj] [DecidableRel Xplus.Adj]
    {S W : Finset V} (hN : ∀ v ∈ S, X.neighborFinset v = W)
    (hle : X ≤ Xplus) (hsub : ∀ ⦃u v : V⦄, Xplus.Adj u v → ¬ X.Adj u v → u ∈ S ∧ v ∈ S)
    (f : V → ℝ) (hconst : ∀ a b : S, f a.1 = f b.1) :
    Xplus.lapMatrix ℝ *ᵥ f = X.lapMatrix ℝ *ᵥ f := by
  ext u; rw [lapMatrix_mulVec_add_induce_of_twins hN hle hsub f u]
  split_ifs with hu
  · have hfS : (fun a : S ↦ f a.1) = f u • (1 : S → ℝ) := by ext a; simp [hconst a ⟨u, hu⟩]
    rw [hfS, Matrix.mulVec_smul, (Xplus.induce (S : Set V)).lapMatrix_mulVec_one_eq_zero ℝ,
      smul_zero, Pi.zero_apply, add_zero]
  · rw [add_zero]

/-- Das's twin-clique Laplacian spectral theorem: given a nonempty twin set `S` with common
neighborhood `W` in `X` and a supergraph `Xplus` adding edges strictly inside `S`, there exist
simultaneous orthonormal eigenbases `bH` of `H = Xplus[S]` and `bV` of `X` and `Xplus` such that
`S.card - 1` eigenvalues equal to `W.card` in `X` are incremented by the nontrivial eigenvalues `μ`
of `H`, while all remaining eigenvalues are unchanged. -/
theorem laplacian_eigenvalues_add_edges_on_twins {V : Type*} [Fintype V] [DecidableEq V]
    (X Xplus : SimpleGraph V) [DecidableRel X.Adj] [DecidableRel Xplus.Adj]
    (S W : Finset V) (hS : 1 ≤ S.card) (hN : ∀ v ∈ S, X.neighborFinset v = W)
    (hle : X ≤ Xplus) (hsub : ∀ ⦃u v : V⦄, Xplus.Adj u v → ¬ X.Adj u v → u ∈ S ∧ v ∈ S) :
    let H := Xplus.induce (S : Set V)
    let d := Fintype.card V - S.card
    ∃ (bH : OrthonormalBasis (Unit ⊕ Fin (S.card - 1)) ℝ (EuclideanSpace ℝ S))
      (bV : OrthonormalBasis (Fin (S.card - 1) ⊕ Unit ⊕ Fin d) ℝ (EuclideanSpace ℝ V))
      (μ : Fin (S.card - 1) → ℝ) (lam : Fin d → ℝ),
      (∀ i : Fin (S.card - 1), 0 ≤ μ i) ∧
      (H.lapMatrix ℝ *ᵥ ⇑(bH (.inl ())) = 0) ∧
      (∀ i : Fin (S.card - 1), H.lapMatrix ℝ *ᵥ ⇑(bH (.inr i)) = μ i • ⇑(bH (.inr i))) ∧
      (∀ i : Fin (S.card - 1),
        X.lapMatrix ℝ *ᵥ ⇑(bV (.inl i)) = (W.card : ℝ) • ⇑(bV (.inl i)) ∧
        Xplus.lapMatrix ℝ *ᵥ ⇑(bV (.inl i)) = ((W.card : ℝ) + μ i) • ⇑(bV (.inl i))) ∧
      (∀ v : V, bV (.inr (.inl ())) v = 1 / Real.sqrt (Fintype.card V : ℝ)) ∧
      (X.lapMatrix ℝ *ᵥ ⇑(bV (.inr (.inl ()))) = 0 ∧
        Xplus.lapMatrix ℝ *ᵥ ⇑(bV (.inr (.inl ()))) = 0) ∧
      (∀ j : Fin d,
        X.lapMatrix ℝ *ᵥ ⇑(bV (.inr (.inr j))) = lam j • ⇑(bV (.inr (.inr j))) ∧
        Xplus.lapMatrix ℝ *ᵥ ⇑(bV (.inr (.inr j))) = lam j • ⇑(bV (.inr (.inr j)))) := by
  classical
  let H : SimpleGraph S := Xplus.induce (S : Set V); let d : ℕ := Fintype.card V - S.card
  have hS_card : Fintype.card S = S.card := Fintype.card_coe S
  have hS_pos : 0 < Fintype.card S := by omega
  have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hV_pos : 0 < Fintype.card V := lt_of_lt_of_le hS hS_le_V
  let uS0 : EuclideanSpace ℝ S := constUnitVec S
  have huS0_norm : ‖uS0‖ = 1 := norm_constUnitVec hS_pos
  let WS : Submodule ℝ (EuclideanSpace ℝ S) := (ℝ ∙ uS0)ᗮ
  have hWS_mem_iff : ∀ z : EuclideanSpace ℝ S, z ∈ WS ↔ ∑ a : S, z a = 0 := fun z ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_constUnitVec_eq_zero_iff hS_pos z
  have hWS_finrank : Module.finrank ℝ WS = S.card - 1 :=
    (finrank_orth_constUnitVec hS_pos).trans (by rw [hS_card])
  let LH : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S := Matrix.toEuclideanLin (H.lapMatrix ℝ)
  have hLH_symm : LH.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (H.isHermitian_lapMatrix ℝ)
  have hLH_uS0 : LH uS0 = 0 := lapMatrix_toEuclideanLin_constUnitVec H
  have hWS_inv : ∀ z ∈ WS, LH z ∈ WS := fun z hz ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hz ⊢
    rw [hLH_symm z uS0, hLH_uS0, inner_zero_right]
  let LHW : WS →ₗ[ℝ] WS := LH.restrict hWS_inv
  have hLHW_symm : LHW.IsSymmetric := hLH_symm.restrict_invariant hWS_inv
  let bH_rest := hLHW_symm.eigenvectorBasis hWS_finrank
  let μ := hLHW_symm.eigenvalues hWS_finrank
  let vecH : (Unit ⊕ Fin (S.card - 1)) → EuclideanSpace ℝ S
    | .inl () => uS0 | .inr i => (bH_rest i : EuclideanSpace ℝ S)
  have hvecH_ortho : Orthonormal ℝ vecH := by
    rw [orthonormal_iff_ite]; rintro (_ | i₁) (_ | i₂)
    · simp [vecH, huS0_norm]
    · simp [vecH, Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bH_rest i₂).2]
    · simp [vecH, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bH_rest i₁).2]
    · change ⟪bH_rest i₁, bH_rest i₂⟫_ℝ = _; simp [bH_rest.inner_eq_ite]
  let bH : OrthonormalBasis (Unit ⊕ Fin (S.card - 1)) ℝ (EuclideanSpace ℝ S) :=
    OrthonormalBasis.mk hvecH_ortho (hvecH_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
        finrank_euclideanSpace, hS_card]; omega)).ge
  have hbH_coe : ∀ t, (bH t : EuclideanSpace ℝ S) = vecH t :=
    fun t ↦ congrFun (OrthonormalBasis.coe_mk hvecH_ortho _) t
  have hbH_eig0 : H.lapMatrix ℝ *ᵥ ⇑(bH (.inl ())) = 0 := by
    rw [hbH_coe]; ext a
    simpa [LH, Matrix.toLpLin_apply, vecH] using congrArg (fun z : EuclideanSpace ℝ S ↦ z a) hLH_uS0
  have hbH_eigi : ∀ i, H.lapMatrix ℝ *ᵥ ⇑(bH (.inr i)) = μ i • ⇑(bH (.inr i)) := fun i ↦ by
    rw [hbH_coe]
    exact congrArg WithLp.ofLp
      (congrArg Subtype.val (hLHW_symm.apply_eigenvectorBasis hWS_finrank i))
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    have hdot1 : (⇑(bH (.inr i)) : S → ℝ) ⬝ᵥ ⇑(bH (.inr i)) = 1 := by
      have hi : ⟪bH (.inr i), bH (.inr i)⟫_ℝ = (⇑(bH (.inr i)) : S → ℝ) ⬝ᵥ ⇑(bH (.inr i)) := by
        rw [PiLp.inner_apply]; rfl
      rw [← hi, real_inner_self_eq_norm_sq, bH.orthonormal.1 (.inr i), one_pow]
    have hquad : 0 ≤ (⇑(bH (.inr i)) : S → ℝ) ⬝ᵥ (H.lapMatrix ℝ *ᵥ ⇑(bH (.inr i))) := by
      rw [← Matrix.toLinearMap₂'_apply', H.lapMatrix_toLinearMap₂' ℝ]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> positivity) (by norm_num)
    rw [hbH_eigi i, dotProduct_smul, smul_eq_mul, hdot1, mul_one] at hquad; exact hquad
  let uV0 : EuclideanSpace ℝ V := constUnitVec V
  have huV0_norm : ‖uV0‖ = 1 := norm_constUnitVec hV_pos
  have huV0_ne : uV0 ≠ 0 := fun h0 ↦ by simp [h0] at huV0_norm
  let U₁ : Submodule ℝ (EuclideanSpace ℝ V) := WS.map (extSub S)
  have huV0_orth : uV0 ∈ U₁ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro x ⟨z, hz, rfl⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [sum_extSub_mul S (fun v ↦ uV0 v) z,
      show ∑ a : S, uV0 a.1 * z a = (1 / Real.sqrt (Fintype.card V : ℝ)) * ∑ a : S, z a by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [uV0, constUnitVec],
      (hWS_mem_iff z).mp hz, mul_zero]
  let U₀ : Submodule ℝ (EuclideanSpace ℝ V) := U₁ ⊔ (ℝ ∙ uV0)
  let U₂ : Submodule ℝ (EuclideanSpace ℝ V) := U₀ᗮ
  have hU1_finrank : Module.finrank ℝ U₁ = S.card - 1 := by
    have hinj : Function.Injective ((extSub S).domRestrict WS) := fun a b h ↦ Subtype.ext
      (PiLp.ext fun ⟨v, hv⟩ ↦ by
        simpa [extSub_apply, hv] using congrArg (fun x : EuclideanSpace ℝ V ↦ x v) h)
    have hrng : U₁ = LinearMap.range ((extSub S).domRestrict WS) := by
      ext x; simp [U₁, Submodule.mem_map]
    rw [hrng, LinearMap.finrank_range_of_inj hinj, hWS_finrank]
  have hU_disj : Disjoint U₁ (ℝ ∙ uV0) := by
    rw [Submodule.disjoint_def]; intro x hx1 hx0
    obtain ⟨r, hx_eq⟩ := Submodule.mem_span_singleton.mp hx0
    rw [Submodule.mem_orthogonal] at huV0_orth
    exact inner_self_eq_zero.mp (by
      nth_rw 2 [← hx_eq]; rw [inner_smul_right, huV0_orth x hx1, mul_zero])
  have hU0_finrank : Module.finrank ℝ U₀ = S.card := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ (ℝ ∙ uV0)
    change Module.finrank ℝ U₀ + Module.finrank ℝ ↥(U₁ ⊓ (ℝ ∙ uV0)) =
      Module.finrank ℝ U₁ + Module.finrank ℝ ↥(ℝ ∙ uV0) at hsup
    rw [hU_disj.eq_bot, finrank_bot, add_zero, hU1_finrank,
      finrank_span_singleton huV0_ne] at hsup; omega
  have hU2_finrank : Module.finrank ℝ U₂ = d := by
    have h1 := Submodule.finrank_add_finrank_orthogonal U₀
    change Module.finrank ℝ U₀ + Module.finrank ℝ U₂ = Module.finrank ℝ (EuclideanSpace ℝ V) at h1
    rw [finrank_euclideanSpace, hU0_finrank] at h1; omega
  let LX : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (X.lapMatrix ℝ)
  have hLX_symm : LX.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (X.isHermitian_lapMatrix ℝ)
  have hU1_inv : ∀ x ∈ U₁, LX x ∈ U₁ := by
    rintro x ⟨z, hz, rfl⟩
    have hLx : LX (extSub S z) = (W.card : ℝ) • extSub S z := PiLp.ext fun v ↦
      congrFun (lapMatrix_mulVec_extSub_of_sum_eq_zero hN z ((hWS_mem_iff z).mp hz)) v
    exact hLx ▸ U₁.smul_mem _ ⟨z, hz, rfl⟩
  have hLX_uV0 : LX uV0 = 0 := lapMatrix_toEuclideanLin_constUnitVec X
  have hU2_inv : ∀ y ∈ U₂, LX y ∈ U₂ := fun y hy ↦ by
    rw [Submodule.mem_orthogonal] at hy ⊢; rintro x hx; rw [← hLX_symm x y]
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    apply hy (LX (x₁ + r • uV0))
    rw [map_add, map_smul, hLX_uV0, smul_zero, add_zero]
    exact Submodule.mem_sup_left (hU1_inv x₁ hx₁)
  let LX2 : U₂ →ₗ[ℝ] U₂ := LX.restrict hU2_inv
  have hLX2_symm : LX2.IsSymmetric := hLX_symm.restrict_invariant hU2_inv
  let b₂ := hLX2_symm.eigenvectorBasis hU2_finrank; let lam := hLX2_symm.eigenvalues hU2_finrank
  let vecV : (Fin (S.card - 1) ⊕ Unit ⊕ Fin d) → EuclideanSpace ℝ V
    | .inl i => extSub S (bH_rest i : EuclideanSpace ℝ S)
    | .inr (.inl ()) => uV0 | .inr (.inr j) => (b₂ j : EuclideanSpace ℝ V)
  have hvecV_ortho : Orthonormal ℝ vecV := by
    have hU1_mem : ∀ i, extSub S (bH_rest i : EuclideanSpace ℝ S) ∈ U₁ :=
      fun i ↦ ⟨(bH_rest i : EuclideanSpace ℝ S), (bH_rest i).2, rfl⟩
    rw [Submodule.mem_orthogonal] at huV0_orth
    have h2_mem : ∀ j x, x ∈ U₀ → ⟪(b₂ j : EuclideanSpace ℝ V), x⟫_ℝ = 0 := fun j x hx ↦ by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal U₀ _).mp (b₂ j).2 x hx
    rw [orthonormal_iff_ite]; rintro (i₁ | ⟨_⟩ | j₁) (i₂ | ⟨_⟩ | j₂)
    · simp only [vecV, inner_extSub, Sum.inl.injEq]; change ⟪bH_rest i₁, bH_rest i₂⟫_ℝ = _
      simp [bH_rest.inner_eq_ite]
    · simp only [vecV, reduceCtorEq, ↓reduceIte]; exact huV0_orth _ (hU1_mem i₁)
    · simp only [vecV, reduceCtorEq, ↓reduceIte]; rw [real_inner_comm]
      exact h2_mem j₂ _ (Submodule.mem_sup_left (hU1_mem i₁))
    · simp only [vecV, reduceCtorEq, ↓reduceIte]; rw [real_inner_comm]
      exact huV0_orth _ (hU1_mem i₂)
    · simp [vecV, huV0_norm]
    · simp only [vecV, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]; rw [real_inner_comm]
      exact h2_mem j₂ uV0 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self uV0))
    · simp only [vecV, reduceCtorEq, ↓reduceIte]
      exact h2_mem j₁ _ (Submodule.mem_sup_left (hU1_mem i₂))
    · simp only [vecV, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact h2_mem j₁ uV0 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self uV0))
    · simp only [vecV, Sum.inr.injEq]; change ⟪b₂ j₁, b₂ j₂⟫_ℝ = _; simp [b₂.inner_eq_ite]
  let bV : OrthonormalBasis (Fin (S.card - 1) ⊕ Unit ⊕ Fin d) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hvecV_ortho (hvecV_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
        finrank_euclideanSpace, d]; omega)).ge
  have hbV_coe : ∀ s, (bV s : EuclideanSpace ℝ V) = vecV s :=
    fun s ↦ congrFun (OrthonormalBasis.coe_mk hvecV_ortho _) s
  have hconst_of_U2 : ∀ y ∈ U₂, ∀ a b : S, (y : EuclideanSpace ℝ V) a.1 = y b.1 := by
    intro y hy a b
    let z : EuclideanSpace ℝ S :=
      WithLp.toLp 2 (fun c : S ↦ (if c = a then (1 : ℝ) else 0) - if c = b then 1 else 0)
    have hz_mem : z ∈ WS := (hWS_mem_iff z).mpr (by simp [z, Finset.sum_sub_distrib])
    have horth := (Submodule.mem_orthogonal _ _).mp hy (extSub S z)
      (Submodule.mem_sup_left ⟨z, hz_mem, rfl⟩)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at horth
    rw [sum_extSub_mul S (fun v ↦ y v) z] at horth
    simpa [z, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using horth
  refine ⟨bH, bV, μ, lam, hμ_nonneg, hbH_eig0, hbH_eigi, ?_, ?_, ?_, ?_⟩
  · intro i
    have hX : X.lapMatrix ℝ *ᵥ ⇑(bV (.inl i)) = (W.card : ℝ) • ⇑(bV (.inl i)) := by
      rw [hbV_coe]
      exact lapMatrix_mulVec_extSub_of_sum_eq_zero hN _ ((hWS_mem_iff _).mp (bH_rest i).2)
    have hXplus : Xplus.lapMatrix ℝ *ᵥ ⇑(bV (.inl i)) =
        ((W.card : ℝ) + μ i) • ⇑(bV (.inl i)) := by
      rw [hbV_coe]; have hH := hbH_eigi i; rw [hbH_coe] at hH; ext u
      rw [lapMatrix_mulVec_add_induce_of_twins hN hle hsub _ u]
      have hX_u := congrFun hX u; rw [hbV_coe] at hX_u; rw [hX_u]
      by_cases hu : u ∈ S
      · have hS_eq : (fun a : S ↦ (vecV (.inl i) : EuclideanSpace ℝ V) a.1) =
            ⇑(bH_rest i : EuclideanSpace ℝ S) := by ext a; simp [vecV, extSub_apply, a.2]
        have hHu := congrFun hH ⟨u, hu⟩; dsimp only [vecV] at hHu ⊢
        simp only [hu, ↓reduceDIte]; rw [hS_eq, hHu]
        simp only [extSub_apply, hu, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]; ring
      · simp [hu, vecV, extSub_apply]
    exact ⟨hX, hXplus⟩
  · intro v; rw [hbV_coe]; simp [vecV, uV0, constUnitVec]
  · have hX : X.lapMatrix ℝ *ᵥ ⇑(bV (.inr (.inl ()))) = 0 := by
      rw [hbV_coe]; ext v
      simpa [LX, Matrix.toLpLin_apply, vecV] using
        congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hLX_uV0
    exact ⟨hX, by rw [lapMatrix_mulVec_eq_of_const_on hN hle hsub _ (fun a b ↦ by
      rw [hbV_coe]; simp [vecV, uV0, constUnitVec]), hX]⟩
  · intro j
    have hX : X.lapMatrix ℝ *ᵥ ⇑(bV (.inr (.inr j))) = lam j • ⇑(bV (.inr (.inr j))) := by
      rw [hbV_coe]; exact congrArg WithLp.ofLp
        (congrArg Subtype.val (hLX2_symm.apply_eigenvectorBasis hU2_finrank j))
    exact ⟨hX, by rw [lapMatrix_mulVec_eq_of_const_on hN hle hsub _ (fun a b ↦ by
      rw [hbV_coe]; exact hconst_of_U2 _ (b₂ j).2 a b), hX]⟩

/-- Characteristic polynomial identity for Das's twin-clique Laplacian shift:
`(X - C |W|)^|S| * charpoly(L(X⁺)) = charpoly(L(X)) * charpoly(L(X⁺[S])).comp (X - C |W|)`. -/
theorem charpoly_lapMatrix_add_clique_on_twins {V : Type*} [Fintype V] [DecidableEq V]
    (X Xplus : SimpleGraph V) [DecidableRel X.Adj] [DecidableRel Xplus.Adj]
    (S W : Finset V) (hS : 1 ≤ S.card) (hN : ∀ v ∈ S, X.neighborFinset v = W)
    (hle : X ≤ Xplus) (hsub : ∀ ⦃u v : V⦄, Xplus.Adj u v → ¬ X.Adj u v → u ∈ S ∧ v ∈ S) :
    (Polynomial.X - Polynomial.C (W.card : ℝ)) ^ S.card * (Xplus.lapMatrix ℝ).charpoly =
      (X.lapMatrix ℝ).charpoly *
        ((Xplus.induce (S : Set V)).lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (W.card : ℝ)) := by
  classical
  obtain ⟨bH, bV, μ, lam, -, hbH0, hbHi, hbV_i, -, hbV_0, hbV_j⟩ :=
    laplacian_eigenvalues_add_edges_on_twins X Xplus S W hS hN hle hsub
  have hchar_H : ((Xplus.induce (S : Set V)).lapMatrix ℝ).charpoly =
      Polynomial.X * ∏ i : Fin (S.card - 1), (Polynomial.X - Polynomial.C (μ i)) := by
    rw [charpoly_eq_prod_of_orthonormalBasis' _ bH (Sum.elim (fun _ ↦ 0) μ) (by
      rintro (⟨⟩ | i)
      · simpa using hbH0
      · exact hbHi i), Fintype.prod_sum_type]; simp
  have hchar_X : (X.lapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (W.card : ℝ)) ^ (S.card - 1) *
        (Polynomial.X * ∏ j : Fin (Fintype.card V - S.card),
          (Polynomial.X - Polynomial.C (lam j))) := by
    rw [charpoly_eq_prod_of_orthonormalBasis' _ bV
      (Sum.elim (fun _ ↦ (W.card : ℝ)) (Sum.elim (fun _ ↦ 0) lam)) (by
        rintro (i | ⟨⟩ | j)
        · exact (hbV_i i).1
        · simpa using hbV_0.1
        · exact (hbV_j j).1),
      Fintype.prod_sum_type, Fintype.prod_sum_type]; simp
  have hchar_Xplus : (Xplus.lapMatrix ℝ).charpoly =
      (∏ i : Fin (S.card - 1), (Polynomial.X - Polynomial.C ((W.card : ℝ) + μ i))) *
        (Polynomial.X * ∏ j : Fin (Fintype.card V - S.card),
          (Polynomial.X - Polynomial.C (lam j))) := by
    rw [charpoly_eq_prod_of_orthonormalBasis' _ bV
      (Sum.elim (fun i ↦ (W.card : ℝ) + μ i) (Sum.elim (fun _ ↦ 0) lam)) (by
        rintro (i | ⟨⟩ | j)
        · exact (hbV_i i).2
        · simpa using hbV_0.2
        · exact (hbV_j j).2),
      Fintype.prod_sum_type, Fintype.prod_sum_type]; simp
  rw [hchar_H, hchar_X, hchar_Xplus, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.prod_comp]
  simp_rw [show ∀ i : Fin (S.card - 1),
      (Polynomial.X - Polynomial.C (μ i)).comp (Polynomial.X - Polynomial.C (W.card : ℝ)) =
        Polynomial.X - Polynomial.C ((W.card : ℝ) + μ i) from fun i ↦ by simp [map_add, sub_sub]]
  rw [show (Polynomial.X - Polynomial.C (W.card : ℝ)) ^ S.card =
    (Polynomial.X - Polynomial.C (W.card : ℝ)) ^ (S.card - 1) *
      (Polynomial.X - Polynomial.C (W.card : ℝ)) by
    conv_lhs => rw [← Nat.sub_add_cancel hS, pow_add, pow_one]]
  ring

/-- If `X.algebraicConnectivity < W.card`, adding edges strictly inside the twin set `S` preserves
algebraic connectivity: `Xplus.algebraicConnectivity = X.algebraicConnectivity`. -/
theorem algebraicConnectivity_eq_of_add_edges_on_twins_of_lt {V : Type*} [Fintype V]
    (X Xplus : SimpleGraph V) [DecidableRel X.Adj]
    (S W : Finset V) (hS : 1 ≤ S.card) (hN : ∀ v ∈ S, X.neighborFinset v = W)
    (hle : X ≤ Xplus) (hsub : ∀ ⦃u v : V⦄, Xplus.Adj u v → ¬ X.Adj u v → u ∈ S ∧ v ∈ S)
    (hlt : X.algebraicConnectivity < (W.card : ℝ)) :
    Xplus.algebraicConnectivity = X.algebraicConnectivity := by
  classical
  by_cases hS1 : S.card = 1
  · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hS1
    have heq : Xplus = X := le_antisymm (fun u v huv ↦ by
      by_contra hnot; obtain ⟨hu, hv⟩ := hsub huv hnot
      rw [hv₀, Finset.mem_singleton] at hu hv; exact huv.ne (hu.trans hv.symm)) hle
    subst heq; rfl
  · have hS2 : 2 ≤ S.card := by omega
    have hS_lt_V : S.card < Fintype.card V := by
      have h := Finset.card_le_univ (S ∪ W)
      rw [Finset.card_union_of_disjoint (disjoint_of_forall_neighborFinset_eq hN)] at h
      have hW_pos : 0 < W.card :=
        Nat.cast_pos.mp (lt_of_le_of_lt (algebraicConnectivity_nonneg X) hlt)
      omega
    have hd_pos : 0 < Fintype.card V - S.card := by omega
    obtain ⟨_, bV, μ, lam, hμ_nonneg, -, -, hbV_i, hbV_const, hbV_0, hbV_j⟩ :=
      laplacian_eigenvalues_add_edges_on_twins X Xplus S W hS hN hle hsub
    have : Nonempty (Fin (Fintype.card V - S.card)) := ⟨⟨0, hd_pos⟩⟩
    obtain ⟨j₀, -, hj₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (Fintype.card V - S.card))) lam
        Finset.univ_nonempty
    let i₀ : Fin (S.card - 1) := ⟨0, by omega⟩
    have hX_eq : X.algebraicConnectivity = min (W.card : ℝ) (lam j₀) := by
      refine algebraicConnectivity_eq_of_orthonormalBasis X bV
        (Sum.elim (fun _ ↦ (W.card : ℝ)) (Sum.elim (fun _ ↦ 0) lam))
        (.inr (.inl ())) (min (W.card : ℝ) (lam j₀)) (c := 1 / Real.sqrt (Fintype.card V : ℝ))
        (by rintro (i | ⟨⟩ | j)
            · exact (hbV_i i).1
            · simpa using hbV_0.1
            · exact (hbV_j j).1)
        hbV_const
        (by rintro (i | ⟨⟩ | j) hs
            · exact min_le_left _ _
            · exact absurd rfl hs
            · exact min_le_of_right_le (hj₀_min j (Finset.mem_univ j))) ?_
      rcases le_total (W.card : ℝ) (lam j₀) with hle_m | hle_m
      · exact ⟨.inl i₀, by simp, (min_eq_left hle_m).symm⟩
      · exact ⟨.inr (.inr j₀), by simp, (min_eq_right hle_m).symm⟩
    have hlam_lt : lam j₀ < (W.card : ℝ) := by
      rw [hX_eq] at hlt
      rcases le_total (W.card : ℝ) (lam j₀) with hle_m | hle_m
      · rw [min_eq_left hle_m] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [min_eq_right hle_m] at hlt; exact hlt
    have hXplus_lam : Xplus.algebraicConnectivity = lam j₀ :=
      algebraicConnectivity_eq_of_orthonormalBasis Xplus bV
        (Sum.elim (fun i ↦ (W.card : ℝ) + μ i) (Sum.elim (fun _ ↦ 0) lam))
        (.inr (.inl ())) (lam j₀) (c := 1 / Real.sqrt (Fintype.card V : ℝ))
        (by rintro (i | ⟨⟩ | j)
            · exact (hbV_i i).2
            · simpa using hbV_0.2
            · exact (hbV_j j).2)
        hbV_const
        (by rintro (i | ⟨⟩ | j) hs
            · dsimp only [Sum.elim_inl]; linarith [hμ_nonneg i]
            · exact absurd rfl hs
            · exact hj₀_min j (Finset.mem_univ j))
        ⟨.inr (.inr j₀), by simp, rfl⟩
    rw [hXplus_lam, hX_eq, min_eq_right hlam_lt.le]

end DasTwinTheorem

/-! ### 3. Line-Graph and Kronecker-Product Tree Characterizations (`lem:linetree`) -/

section TreeAndLineGraph

/-- A finite tree `T` satisfies `a(L(T)) = 1` if and only if `T` is isomorphic to a double star
`doubleStarPathGraph 1 s t` with `1 ≤ s` and `1 ≤ t`. -/
theorem algebraicConnectivity_lineGraph_eq_one_iff {V : Type*} [Finite V]
    (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree) :
    T.lineGraph.algebraicConnectivity = 1 ↔
      ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Nonempty (T ≃g doubleStarPathGraph 1 s t) := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro ha
    have hns : ¬ IsStarGraph T := by
      rintro ⟨r, rfl⟩; rw [(lineGraph_starGraph_iso_top r).algebraicConnectivity_eq] at ha
      by_cases hsub : Subsingleton {x : V // x ≠ r}
      · rw [algebraicConnectivity_of_subsingleton] at ha; norm_num at ha
      · have hnt : Nontrivial {x : V // x ≠ r} := not_subsingleton_iff_nontrivial.mp hsub
        rw [algebraicConnectivity_top] at ha
        have h2 : (2 : ℝ) ≤ Fintype.card {x : V // x ≠ r} :=
          by exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr hnt
        linarith
    obtain ⟨e₀, he₀⟩ := exists_isCutVertex_lineGraph_of_not_isStarGraph hT hns
    have huniv : T.lineGraph.IsUniversal e₀ :=
      (algebraicConnectivity_eq_one_iff_isUniversal_of_isCutVertex T.lineGraph he₀).mp ha
    rcases e₀ with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet] at huv
    have huv_ne : u ≠ v := huv.ne
    have hedge_mem : ∀ {x y : V}, T.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v := fun {x y} hxy ↦ by
      let e : T.edgeSet := ⟨s(x, y), hxy⟩
      by_cases he : e = ⟨s(u, v), huv⟩
      · have hx : x ∈ s(u, v) := by rw [← Subtype.mk.inj he]; simp
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> tauto
      · obtain ⟨-, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.mp (huniv (Ne.symm he))
        rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hz2 with h | h <;> tauto
    have hno_tri : ∀ {x : V}, T.Adj u x → T.Adj v x → False := fun {x} hux hvx ↦
      hT.isAcyclic.cliqueFree_three {u, v, x} (is3Clique_triple_iff.mpr ⟨huv, hux, hvx⟩)
    let Su : Finset V := Finset.univ.filter fun x ↦ T.Adj u x ∧ x ≠ v
    let Sv : Finset V := Finset.univ.filter fun x ↦ T.Adj v x ∧ x ≠ u
    have hfilter_ne : ∀ {a b : V}, T.Adj a b →
        (∀ {x y : V}, T.Adj x y → x = a ∨ x = b ∨ y = a ∨ y = b) →
        (Finset.univ.filter fun x ↦ T.Adj a x ∧ x ≠ b).Nonempty := fun {a b} hab hmem ↦ by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      refine hns ⟨b, eq_starGraph_of_isUniversal_of_cliqueFree_three ?_
        hT.isAcyclic.cliqueFree_three⟩
      intro x hxb
      by_cases hxa : x = a
      · exact hxa ▸ hab.symm
      · obtain ⟨p⟩ := hT.connected x a
        cases p with
        | nil => exact (hxa rfl).elim
        | @cons _ y _ hxy _ =>
          rcases hmem hxy with rfl | rfl | hya | hyb
          · exact (hxa rfl).elim
          · exact (hxb rfl).elim
          · exfalso; rw [hya] at hxy
            exact Finset.notMem_empty x
              (hEmp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, hxb.symm⟩)
          · exact hyb ▸ hxy.symm
    have hSu_ne : Su.Nonempty := hfilter_ne huv hedge_mem
    have hSv_ne : Sv.Nonempty := hfilter_ne huv.symm fun {x y} hxy ↦ by
      rcases hedge_mem hxy with rfl | rfl | rfl | rfl <;> tauto
    have hcover : ∀ x : V, x ≠ u → x ≠ v → x ∈ Su ∨ x ∈ Sv := fun x hxu hxv ↦ by
      obtain ⟨p⟩ := hT.connected x u
      cases p with
      | nil => exact (hxu rfl).elim
      | @cons _ y _ hxy _ =>
        rcases hedge_mem hxy with rfl | rfl | hyu | hyv
        · exact (hxu rfl).elim
        · exact (hxv rfl).elim
        · exact Or.inl (by simp [Su, hyu ▸ hxy.symm, hxv])
        · exact Or.inr (by simp [Sv, hyv ▸ hxy.symm, hxu])
    let eu := Su.equivFin; let ev := Sv.equivFin
    let toFun : V → Fin (1 + 1) ⊕ Fin Su.card ⊕ Fin Sv.card := fun x ↦
      if hx : x = u then .inl 0 else if hx' : x = v then .inl 1
      else if hxu : x ∈ Su then .inr (.inl (eu ⟨x, hxu⟩))
      else .inr (.inr (ev ⟨x, (hcover x hx hx').resolve_left hxu⟩))
    let invFun : Fin (1 + 1) ⊕ Fin Su.card ⊕ Fin Sv.card → V
      | .inl i => if i = 0 then u else v
      | .inr (.inl a) => (eu.symm a).1 | .inr (.inr b) => (ev.symm b).1
    have hSu_prop : ∀ a : Fin Su.card, T.Adj u (eu.symm a).1 ∧
        (eu.symm a).1 ≠ u ∧ (eu.symm a).1 ≠ v := fun a ↦ by
      have ha := (Finset.mem_filter.mp (eu.symm a).2).2; exact ⟨ha.1, ha.1.ne.symm, ha.2⟩
    have hSv_prop : ∀ b : Fin Sv.card, T.Adj v (ev.symm b).1 ∧
        (ev.symm b).1 ≠ u ∧ (ev.symm b).1 ≠ v := fun b ↦ by
      have hb := (Finset.mem_filter.mp (ev.symm b).2).2; exact ⟨hb.1, hb.2, hb.1.ne.symm⟩
    have hright : Function.RightInverse invFun toFun := by
      rintro (i | a | b)
      · fin_cases i <;> simp [toFun, invFun, huv_ne.symm]
      · obtain ⟨-, h1, h2⟩ := hSu_prop a; simp [toFun, invFun, h1, h2, (eu.symm a).2]
      · obtain ⟨-, h1, h2⟩ := hSv_prop b
        have hnsu : (ev.symm b).1 ∉ Su := fun hm ↦
          hno_tri (Finset.mem_filter.mp hm).2.1 (hSv_prop b).1
        simp [toFun, invFun, h1, h2, hnsu]
    have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
      by_cases hxu : x = u
      · subst hxu; simp [toFun, invFun]
      · by_cases hxv : x = v
        · subst hxv; simp [toFun, invFun, huv_ne.symm]
        · by_cases hm : x ∈ Su <;> simp [toFun, invFun, hxu, hxv, hm]
    have hno_edge_out : ∀ {x y : V}, x ≠ u → x ≠ v → y ≠ u → y ≠ v → ¬ T.Adj x y :=
      fun h1 h2 h3 h4 h ↦ by rcases hedge_mem h with rfl | rfl | rfl | rfl <;> contradiction
    have h0L : ∀ (i : Fin 2) (a : Fin Su.card),
        (doubleStarPathGraph 1 Su.card Sv.card).Adj (.inl i) (.inr (.inl a)) ↔
          T.Adj (invFun (.inl i)) (invFun (.inr (.inl a))) := fun i a ↦ by
      fin_cases i
      · exact iff_of_true (by simp) (by simpa [invFun] using (hSu_prop a).1)
      · exact iff_of_false (by simp) fun h ↦ hno_tri (hSu_prop a).1 (by simpa [invFun] using h)
    have h0R : ∀ (i : Fin 2) (b : Fin Sv.card),
        (doubleStarPathGraph 1 Su.card Sv.card).Adj (.inl i) (.inr (.inr b)) ↔
          T.Adj (invFun (.inl i)) (invFun (.inr (.inr b))) := fun i b ↦ by
      fin_cases i
      · exact iff_of_false (by simp) fun h ↦ hno_tri (by simpa [invFun] using h) (hSv_prop b).1
      · exact iff_of_true (by simp) (by simpa [invFun] using (hSv_prop b).1)
    have hinv_adj : ∀ p q : Fin (1 + 1) ⊕ Fin Su.card ⊕ Fin Sv.card,
        (doubleStarPathGraph 1 Su.card Sv.card).Adj p q ↔ T.Adj (invFun p) (invFun q) := by
      rintro (i | a₁ | b₁) (j | a₂ | b₂)
      · fin_cases i <;> fin_cases j <;> simp [invFun, pathGraph_adj, huv, huv.symm]
      · exact h0L i a₂
      · exact h0R i b₂
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := T)]; exact h0L j a₁
      · exact iff_of_false (by simp)
          (hno_edge_out (hSu_prop a₁).2.1 (hSu_prop a₁).2.2 (hSu_prop a₂).2.1 (hSu_prop a₂).2.2)
      · exact iff_of_false (by simp)
          (hno_edge_out (hSu_prop a₁).2.1 (hSu_prop a₁).2.2 (hSv_prop b₂).2.1 (hSv_prop b₂).2.2)
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := T)]; exact h0R j b₁
      · exact iff_of_false (by simp)
          (hno_edge_out (hSv_prop b₁).2.1 (hSv_prop b₁).2.2 (hSu_prop a₂).2.1 (hSu_prop a₂).2.2)
      · exact iff_of_false (by simp)
          (hno_edge_out (hSv_prop b₁).2.1 (hSv_prop b₁).2.2 (hSv_prop b₂).2.1 (hSv_prop b₂).2.2)
    exact ⟨Su.card, Sv.card, Finset.card_pos.mpr hSu_ne, Finset.card_pos.mpr hSv_ne, ⟨{
      toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright
      map_rel_iff' := fun {x y} ↦ by
        change (doubleStarPathGraph 1 Su.card Sv.card).Adj (toFun x) (toFun y) ↔ T.Adj x y
        rw [hinv_adj (toFun x) (toFun y), hleft x, hleft y] }⟩⟩
  · rintro ⟨s, t, hs, ht, ⟨iso⟩⟩
    rw [iso.lineGraph.algebraicConnectivity_eq]
    exact (algebraicConnectivity_eq_one_iff_isUniversal_of_isCutVertex
      (doubleStarPathGraph 1 s t).lineGraph
      (isCutVertex_doubleStarSpineEdge hs ht)).mpr (isUniversal_doubleStarSpineEdge s t)

/-- If a tree `T` has at most `2` vertices, then `betaProd m T` has algebraic connectivity `0` for
every `m : ℕ`. -/
theorem algebraicConnectivity_betaProd_of_card_le_two {V : Type*} [Fintype V]
    (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree) (hcard : Fintype.card V ≤ 2)
    (m : ℕ) : (betaProd m T).algebraicConnectivity = 0 := by
  have hE : Fintype.card T.edgeSet ≤ 1 := by
    have h := hT.card_edgeFinset; rw [edgeFinset_card] at h; omega
  have : Subsingleton T.edgeSet := Fintype.card_le_one_iff_subsingleton.mp hE
  exact algebraicConnectivity_tensorProd_top_of_subsingleton T.lineGraph m

private lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  by_contra! h; rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have ha := pathGraph_adj.mp ((mem_neighborFinset ..).mp (hs_sub (show a ∈ s by simp [hs_eq])))
  have hb := pathGraph_adj.mp ((mem_neighborFinset ..).mp (hs_sub (show b ∈ s by simp [hs_eq])))
  have hc := pathGraph_adj.mp ((mem_neighborFinset ..).mp (hs_sub (show c ∈ s by simp [hs_eq])))
  have h1 : a.1 ≠ b.1 := fun h' ↦ hab (Fin.ext h')
  have h2 : a.1 ≠ c.1 := fun h' ↦ hac (Fin.ext h')
  have h3 : b.1 ≠ c.1 := fun h' ↦ hbc (Fin.ext h')
  omega

/-- For a finite tree `T` on at least `3` vertices and `m ≥ 2`, `a(β_m(T)) = 0` if and only if
`m = 2` and `T` is isomorphic to a path graph. -/
theorem algebraicConnectivity_betaProd_eq_zero_iff {V : Type*} [Fintype V]
    (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {m : ℕ} (hm : 2 ≤ m) :
    (betaProd m T).algebraicConnectivity = 0 ↔
      m = 2 ∧ Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  have hE : 2 ≤ Fintype.card T.edgeSet := by
    have h := hT.card_edgeFinset; rw [edgeFinset_card] at h; omega
  have hnt : Nontrivial T.edgeSet := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hLconn : T.lineGraph.Connected := hT.connected.lineGraph_connected
  have hzero_iff : (betaProd m T).algebraicConnectivity = 0 ↔
      ¬ 0 < (betaProd m T).algebraicConnectivity := by
    have hnn := algebraicConnectivity_nonneg (betaProd m T)
    exact ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) hnn⟩
  rw [hzero_iff, betaProd_def, algebraicConnectivity_tensorProd_top_pos_iff T.lineGraph hm]
  constructor
  · intro hnot
    have hm2 : m = 2 := by by_contra hm_ne; exact hnot ⟨hLconn, Or.inl (by omega)⟩
    have hbip : T.lineGraph.IsBipartite := by by_contra hnb; exact hnot ⟨hLconn, Or.inr hnb⟩
    rw [isBipartite_lineGraph_iff_degree_le_two hT] at hbip
    exact ⟨hm2, hT.nonempty_iso_pathGraph_of_degree_le_two hbip⟩
  · rintro ⟨rfl, ⟨iso⟩⟩ ⟨-, h3 | hnb⟩
    · omega
    · apply hnb; rw [isBipartite_lineGraph_iff_degree_le_two hT]
      intro v; rw [← iso.degree_eq v]; exact degree_pathGraph_le_two _ _

/-- For every non-star finite tree `T` and `m ≥ 2`, `a(β_m(T)) ≤ m - 1`. -/
theorem algebraicConnectivity_betaProd_le_sub_one_of_not_isStarGraph {V : Type*}
    (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree) (hns : ¬ IsStarGraph T)
    {m : ℕ} (hm : 2 ≤ m) :
    (betaProd m T).algebraicConnectivity ≤ (m : ℝ) - 1 := by
  obtain ⟨e, he⟩ := exists_isCutVertex_lineGraph_of_not_isStarGraph hT hns
  exact algebraicConnectivity_betaProd_le_of_isCutVertex T hm he (three_le_card_of_isCutVertex he)

/-- For a finite tree `T` on `n ≥ 3` vertices and `m ≥ 2`, `a(β_m(T)) = (n - 2)(m - 1) - 1` if
and only if `T` is a star graph. -/
theorem algebraicConnectivity_betaProd_eq_star_iff {V : Type*} [Fintype V]
    (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {m : ℕ} (hm : 2 ≤ m) :
    (betaProd m T).algebraicConnectivity = ((Fintype.card V : ℝ) - 2) * ((m : ℝ) - 1) - 1 ↔
      IsStarGraph T := by
  classical
  constructor
  · intro ha; by_contra hns
    have hle := algebraicConnectivity_betaProd_le_sub_one_of_not_isStarGraph T hT hns hm
    obtain ⟨e, he⟩ := exists_isCutVertex_lineGraph_of_not_isStarGraph hT hns
    have hE3 : 3 ≤ Fintype.card T.edgeSet := three_le_card_of_isCutVertex he
    have hV4 : 4 ≤ Fintype.card V := by
      have h := hT.card_edgeFinset; rw [edgeFinset_card] at h; omega
    rcases Nat.eq_or_lt_of_le hV4 with hV4' | hV5
    · by_cases hm2 : m = 2
      · subst hm2
        have hdeg : ∀ v : V, T.degree v ≤ 2 := fun v ↦ by
          by_contra! hgt; have hlt_deg := T.degree_lt_card_verts v
          have hcard_eq : (T.neighborFinset v).card = (({v} : Finset V)ᶜ).card := by
            rw [card_neighborFinset_eq_degree, Finset.card_compl, Finset.card_singleton]; omega
          have huniv : T.IsUniversal v := fun w hwv ↦ by
            rw [← mem_neighborFinset, Finset.eq_of_subset_of_card_le
              (fun u hu ↦ by rw [mem_neighborFinset] at hu; simp [hu.ne.symm]) hcard_eq.ge]
            simp [hwv.symm]
          exact hns ⟨v, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv
            hT.isAcyclic.cliqueFree_three⟩
        obtain ⟨iso⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
        have ha0 := (algebraicConnectivity_betaProd_eq_zero_iff T hT hcard (by norm_num)).mpr
          ⟨rfl, ⟨iso⟩⟩
        rw [← hV4'] at ha; norm_num at ha; linarith
      · have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
        rw [← hV4'] at ha; norm_num at ha; linarith
    · have hV5_r : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV5
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
  · rintro ⟨r, rfl⟩
    let eqV : {x : V // x ≠ r} ≃ Fin (Fintype.card V - 1) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
    let eL : (starGraph r).lineGraph ≃g (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) :=
      (lineGraph_starGraph_iso_top r).trans
        { toEquiv := eqV, map_rel_iff' := fun {a b} ↦ by simp [top_adj, eqV.injective.ne_iff] }
    let eB : betaProd m (starGraph r) ≃g
        (⊤ : SimpleGraph (Fin (Fintype.card V - 1))).tensorProd (⊤ : SimpleGraph (Fin m)) :=
      { toEquiv := Equiv.prodCongr eL.toEquiv (Equiv.refl (Fin m))
        map_rel_iff' := fun {x y} ↦ by
          change ((⊤ : SimpleGraph (Fin (Fintype.card V - 1))).Adj (eL x.1) (eL y.1) ∧
            x.2 ≠ y.2) ↔ _
          simp [eL.map_rel_iff] }
    rw [eB.algebraicConnectivity_eq, algebraicConnectivity_top_tensorProd_top hcard hm]

/-- Exact characterization of which star graphs belong to `classS m`: only `K_{1, 2}` for `m ≥ 3`
and `K_{1, 3}` for `m = 2`. -/
theorem classS_iff_of_isStarGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hstar : IsStarGraph T) (m : ℕ) :
    classS m T ↔ (Fintype.card V = 3 ∧ 3 ≤ m) ∨ (Fintype.card V = 4 ∧ m = 2) := by
  classical
  rw [classS_def (instE := inferInstance)]
  have hT : T.IsTree := hstar.isTree
  constructor
  · rintro ⟨-, hpos, hle⟩
    have hm2 : 2 ≤ m := by
      by_contra! hm1
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> norm_num at hle <;> linarith
    have hcard3 : 3 ≤ Fintype.card V := by
      by_contra! hle2; linarith [algebraicConnectivity_betaProd_of_card_le_two T hT (by omega) m]
    have ha := (algebraicConnectivity_betaProd_eq_star_iff T hT hcard3 hm2).mpr hstar
    rw [ha] at hpos hle
    have hV_le4 : Fintype.card V ≤ 4 := by
      by_contra! h5
      have h5_r : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h5
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    rcases (by omega : Fintype.card V = 3 ∨ Fintype.card V = 4) with h3 | h4
    · rw [h3] at hpos
      have hm3 : 3 ≤ m := by
        by_contra! hm_lt; have hm_eq : m = 2 := by omega
        rw [hm_eq] at hpos; norm_num at hpos
      exact Or.inl ⟨h3, hm3⟩
    · rw [h4] at hle
      have hm_eq : m = 2 := by
        by_contra hm_ne; have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
        norm_num at hle; linarith
      exact Or.inr ⟨h4, hm_eq⟩
  · rintro (⟨h3, hm3⟩ | ⟨h4, rfl⟩)
    · have ha :=
        (algebraicConnectivity_betaProd_eq_star_iff T hT (by omega) (by omega : 2 ≤ m)).mpr hstar
      have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      rw [ha, h3]; refine ⟨hT, ?_, ?_⟩ <;> norm_num; linarith
    · have ha :=
        (algebraicConnectivity_betaProd_eq_star_iff T hT (by omega) (by norm_num : 2 ≤ 2)).mpr hstar
      rw [ha, h4]; norm_num; exact hT

/-- Any star graph belonging to `classS m` is either `K_{1, 2}` (with `m ≥ 3`) or `K_{1, 3}` (with
`m = 2`). -/
theorem classS_not_isStarGraph_cases {V : Type*} [Fintype V] {T : SimpleGraph V} {m : ℕ}
    (hS : classS m T) (hstar : IsStarGraph T) :
    (Fintype.card V = 3 ∧ 3 ≤ m) ∨ (Fintype.card V = 4 ∧ m = 2) :=
  (classS_iff_of_isStarGraph hstar m).mp hS

end TreeAndLineGraph

/-! ### 4. Line Graph of the Double-Star Path Tree `T(k, s, t)` -/

section DoubleStarLineGraph

private def addCliqueOn {V : Type*} (X : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := X.Adj x y ∨ (x ∈ S ∧ y ∈ S ∧ x ≠ y)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
    fun ⟨hx, hy, hne⟩ ↦ Or.inr ⟨hy, hx, hne.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (X.loopless.irrefl _) fun ⟨_, _, hne⟩ ↦ hne rfl⟩

private lemma algebraicConnectivity_addCliqueOn_eq {V : Type*} [Fintype V]
    (X : SimpleGraph V) [DecidableRel X.Adj] (S W : Finset V) (hS : 1 ≤ S.card)
    (hN : ∀ v ∈ S, X.neighborFinset v = W) (hlt : X.algebraicConnectivity < (W.card : ℝ)) :
    (addCliqueOn X S).algebraicConnectivity = X.algebraicConnectivity :=
  algebraicConnectivity_eq_of_add_edges_on_twins_of_lt X (addCliqueOn X S) S W hS hN
    (fun {_ _} h ↦ Or.inl h) (fun {_ _} huv hnot ↦ by
      rcases huv with h | ⟨hx, hy, -⟩
      · exact (hnot h).elim
      · exact ⟨hx, hy⟩) hlt

/-- For `k ≥ 2`, `s ≥ 1`, and `t ≥ 1`, the algebraic connectivity of the line graph of
`T(k, s, t)` equals that of `T(k - 1, s, t)`. -/
theorem algebraicConnectivity_lineGraph_doubleStarPathGraph {k s t : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (doubleStarPathGraph k s t).lineGraph.algebraicConnectivity =
      (doubleStarPathGraph (k - 1) s t).algebraicConnectivity := by
  classical
  let X₀ := doubleStarPathGraph (k - 1) s t
  let S₁ : Finset (Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t) :=
    Finset.univ.image (fun a : Fin s ↦ Sum.inr (.inl a))
  let S₂ : Finset (Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t) :=
    Finset.univ.image (fun b : Fin t ↦ Sum.inr (.inr b))
  let X₁ := addCliqueOn X₀ S₁; let X₂ := addCliqueOn X₁ S₂
  have hX0_lt1 : X₀.algebraicConnectivity < 1 := by
    have h0_ne_last : (0 : Fin ((k - 1) + 1)) ≠ Fin.last (k - 1) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    have hT0 : X₀.IsTree := isTree_doubleStarPathGraph (k - 1) s t
    have hwalk_v0 : ∀ {z : Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t},
        z ≠ .inr (.inl ⟨0, hs⟩) → ∀ (q : X₀.Walk (.inr (.inl ⟨0, hs⟩)) z),
          Sum.inl 0 ∈ q.support := fun {z} hza q ↦ by
      cases q with
      | nil => exact (hza rfl).elim
      | @cons _ y _ hay q' =>
        have hy : y = .inl 0 := by rcases y with j | c | d <;> simp_all [X₀]
        subst hy; exact List.mem_cons_of_mem _ (Walk.start_mem_support q')
    have hv₀_cut : X₀.IsCutVertex (.inl 0) := isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨.inr (.inl ⟨0, hs⟩), .inr (.inr ⟨0, ht⟩), by simp, by simp,
        hT0.connected (.inr (.inl ⟨0, hs⟩)) (.inr (.inr ⟨0, ht⟩)),
        fun q ↦ hwalk_v0 (by simp) q⟩
    have hnu : ¬ X₀.IsUniversal (.inl 0) := fun huniv ↦
      h0_ne_last (huniv (show (.inl 0 : Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t) ≠
        .inr (.inr ⟨0, ht⟩) by simp)).symm
    exact lt_of_le_of_ne
      (algebraicConnectivity_le_one_of_isCutVertex X₀ hv₀_cut (by simp; omega))
      (fun ha ↦ hnu ((algebraicConnectivity_eq_one_iff_isUniversal_of_isCutVertex X₀
        hv₀_cut).mp ha))
  have hX1_eq : X₁.algebraicConnectivity = X₀.algebraicConnectivity :=
    algebraicConnectivity_addCliqueOn_eq X₀ S₁ {.inl 0}
      (Finset.card_pos.mpr ⟨.inr (.inl ⟨0, hs⟩),
        Finset.mem_image.mpr ⟨⟨0, hs⟩, Finset.mem_univ _, rfl⟩⟩)
      (fun v hv ↦ by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
        ext y; simp only [mem_neighborFinset, Finset.mem_singleton]
        rcases y with j | c | d <;> simp [X₀])
      (by simpa using hX0_lt1)
  have hX2_eq : X₂.algebraicConnectivity = X₁.algebraicConnectivity :=
    algebraicConnectivity_addCliqueOn_eq X₁ S₂ {.inl (Fin.last (k - 1))}
      (Finset.card_pos.mpr ⟨.inr (.inr ⟨0, ht⟩),
        Finset.mem_image.mpr ⟨⟨0, ht⟩, Finset.mem_univ _, rfl⟩⟩)
      (fun v hv ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
        ext y; simp only [mem_neighborFinset, Finset.mem_singleton]
        rcases y with j | c | d <;> simp [X₁, addCliqueOn, S₁, X₀])
      (by rw [hX1_eq]; simpa using hX0_lt1)
  let iso : (doubleStarPathGraph k s t).lineGraph ≃g X₂ :=
    { toEquiv := lineGraphDoubleStarEquiv k s t hk
      map_rel_iff' := fun {e₁ e₂} ↦ by
        have h := lineGraphDoubleStarEquiv_symm_adj_iff hk
          ((lineGraphDoubleStarEquiv k s t hk) e₁) ((lineGraphDoubleStarEquiv k s t hk) e₂)
        simp only [Equiv.symm_apply_apply] at h; change X₂.Adj _ _ ↔ _
        rw [h]; simp only [X₂, X₁, addCliqueOn, S₁, S₂, Finset.mem_image, Finset.mem_univ,
          true_and, X₀]
        constructor
        · rintro ((h0 | ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hne⟩) | ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, hne⟩)
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨a₁, a₂, fun h ↦ hne (by rw [← ha₁, ← ha₂, h]),
              ha₁.symm, ha₂.symm⟩)
          · exact Or.inr (Or.inr ⟨b₁, b₂, fun h ↦ hne (by rw [← hb₁, ← hb₂, h]),
              hb₁.symm, hb₂.symm⟩)
        · rintro (h0 | ⟨a₁, a₂, hne, h1, h2⟩ | ⟨b₁, b₂, hne, h1, h2⟩)
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr ⟨⟨a₁, h1.symm⟩, ⟨a₂, h2.symm⟩,
              fun h ↦ hne (Sum.inl.inj (Sum.inr.inj (h1.symm.trans (h.trans h2))))⟩)
          · exact Or.inr ⟨⟨b₁, h1.symm⟩, ⟨b₂, h2.symm⟩,
              fun h ↦ hne (Sum.inr.inj (Sum.inr.inj (h1.symm.trans (h.trans h2))))⟩ }
  rw [iso.algebraicConnectivity_eq, hX2_eq, hX1_eq]

private lemma sum_pathGraph_rayleigh_eq {r : ℕ} (f : Fin (r + 1) → ℝ) :
    ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        (if (pathGraph (r + 1)).Adj i j then (f i - f j) ^ 2 else 0) =
      2 * ∑ i : Fin r, (f ⟨i.1, by omega⟩ - f ⟨i.1 + 1, by omega⟩) ^ 2 := by
  have hterm : ∀ i j : Fin (r + 1),
      (if (pathGraph (r + 1)).Adj i j then (f i - f j) ^ 2 else 0) =
        (if i.1 + 1 = j.1 then (f i - f j) ^ 2 else 0) +
          (if j.1 + 1 = i.1 then (f i - f j) ^ 2 else 0) := fun i j ↦ by
    by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1
    · omega
    · simp [pathGraph_adj, h1, h2]
    · simp [pathGraph_adj, h1, h2]
    · simp [pathGraph_adj, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
      (if i.1 + 1 = j.1 then (f i - f j) ^ 2 else 0) =
      ∑ i : Fin r, (f ⟨i.1, by omega⟩ - f ⟨i.1 + 1, by omega⟩) ^ 2 := by
    have hinner : ∀ i : Fin (r + 1),
        ∑ j : Fin (r + 1), (if i.1 + 1 = j.1 then (f i - f j) ^ 2 else 0) =
          if hi : i.1 < r then (f i - f ⟨i.1 + 1, by omega⟩) ^ 2 else 0 := fun i ↦ by
      split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
        · simp
        · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun heq ↦ hj (Fin.ext heq.symm)]
        · simp
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]
    simp_rw [hinner]
    rw [Fin.sum_univ_castSucc, show (if hi : (Fin.last r).1 < r then
        (f (Fin.last r) - f ⟨(Fin.last r).1 + 1, by omega⟩) ^ 2 else 0) = 0 by simp, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]; rfl
  have h2 : ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
      (if j.1 + 1 = i.1 then (f i - f j) ^ 2 else 0) =
      ∑ i : Fin r, (f ⟨i.1, by omega⟩ - f ⟨i.1 + 1, by omega⟩) ^ 2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    split_ifs <;> ring
  rw [h1, h2, two_mul]

private lemma sum_sum_ite_adj_sq_comm {α β γ : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph γ) [DecidableRel G.Adj] (f : α → γ) (g : β → γ) (u : γ → ℝ) :
    ∑ b : β, ∑ a : α, (if G.Adj (g b) (f a) then (u (g b) - u (f a)) ^ 2 else 0) =
      ∑ a : α, ∑ b : β, (if G.Adj (f a) (g b) then (u (f a) - u (g b)) ^ 2 else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : G.Adj (f a) (g b)
  · simp only [h, h.symm, ↓reduceIte]; ring
  · simp only [h, mt Adj.symm h, ↓reduceIte]

/-- For `1 ≤ r`, `1 ≤ s`, `1 ≤ t`, and `6 ≤ r + 1 + s + t`, the double-star path tree
`T(r, s, t)` satisfies `a(T(r, s, t)) < 49 / 100`. -/
theorem algebraicConnectivity_doubleStarPathGraph_lt {r s t : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 6 ≤ r + 1 + s + t) :
    (doubleStarPathGraph r s t).algebraicConnectivity < (49 : ℝ) / 100 := by
  let M : ℝ := 1 + 2 * (s : ℝ); let N : ℝ := 1 + 2 * (t : ℝ)
  let u : Fin (r + 1) ⊕ Fin s ⊕ Fin t → ℝ := fun x ↦ match x with
    | .inl i => if i = 0 then N else if i = Fin.last r then -M else 0
    | .inr (.inl _) => 2 * N | .inr (.inr _) => -2 * M
  have h0_ne_last : (0 : Fin (r + 1)) ≠ Fin.last r := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hu_path_split : ∀ g : ℝ → ℝ, g 0 = 0 →
      ∑ i : Fin (r + 1), g (u (.inl i)) = g N + g (-M) := fun g hg0 ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ g (u (.inl i))) (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) (fun i ↦ g (u (.inl i)))
        (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase 0).erase (Fin.last r), g (u (.inl i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [u, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
          (Finset.mem_erase.mp hi).1, hg0]
    simp [u, h0_ne_last.symm, hrest]
  have hu0 : ∑ x : Fin (r + 1) ⊕ Fin s ⊕ Fin t, u x = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      show ∑ i, u (.inl i) = N + (-M) from hu_path_split id rfl]
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M, N]; ring
  have husq : ∑ x : Fin (r + 1) ⊕ Fin s ⊕ Fin t, u x ^ 2 =
      (1 + 4 * (s : ℝ)) * N ^ 2 + (1 + 4 * (t : ℝ)) * M ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hu_path_split (fun z ↦ z ^ 2) (by norm_num)]
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have husq_pos : 0 < ∑ x : Fin (r + 1) ⊕ Fin s ⊕ Fin t, u x ^ 2 := by
    have hM_pos : 0 < M := by positivity
    have hN_pos : 0 < N := by positivity
    rw [husq]; positivity
  have hL_edge : ∑ i : Fin (r + 1), ∑ a : Fin s,
      (if (doubleStarPathGraph r s t).Adj (.inl i) (.inr (.inl a))
        then (u (.inl i) - u (.inr (.inl a))) ^ 2 else 0) = (s : ℝ) * N ^ 2 := by
    simp only [doubleStarPathGraph_adj_inl_inr_inl, u]
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hR_edge : ∑ i : Fin (r + 1), ∑ b : Fin t,
      (if (doubleStarPathGraph r s t).Adj (.inl i) (.inr (.inr b))
        then (u (.inl i) - u (.inr (.inr b))) ^ 2 else 0) = (t : ℝ) * M ^ 2 := by
    simp only [doubleStarPathGraph_adj_inl_inr_inr, u]
    rw [Finset.sum_eq_single (Fin.last r) (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp only [↓reduceIte, h0_ne_last.symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hP_edge : ∑ i : Fin r,
      (u (.inl ⟨i.1, by omega⟩) - u (.inl ⟨i.1 + 1, by omega⟩)) ^ 2 =
      if r = 1 then (M + N) ^ 2 else N ^ 2 + M ^ 2 := by
    by_cases hr1 : r = 1
    · subst hr1; simp only [↓reduceIte, Fin.sum_univ_one, Fin.val_zero, zero_add]
      have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      have h1L : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
      simp only [u, h0, h1L, ↓reduceIte, h0_ne_last.symm]; ring
    · simp only [hr1, ↓reduceIte]
      let i0 : Fin r := ⟨0, by omega⟩; let il : Fin r := ⟨r - 1, by omega⟩
      have hi0_ne : i0 ≠ il := fun h ↦ by have := congrArg Fin.val h; simp [i0, il] at this; omega
      have hmk : ∀ (a : ℕ) (ha : a < r + 1), (0 < a → (⟨a, ha⟩ : Fin (r + 1)) ≠ 0) ∧
          (a < r → (⟨a, ha⟩ : Fin (r + 1)) ≠ Fin.last r) := fun a ha ↦
        ⟨fun h0 h ↦ by have := congrArg Fin.val h; simp at this; omega,
         fun hr' h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase (Finset.univ.erase i0) _
          (Finset.mem_erase.mpr ⟨hi0_ne.symm, Finset.mem_univ il⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase il,
          (u (.inl ⟨i.1, by omega⟩) - u (.inl ⟨i.1 + 1, by omega⟩)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hil : i.1 ≠ r - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hi0 : i.1 ≠ 0 := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have h1 := hmk i.1 (by omega); have h2 := hmk (i.1 + 1) (by omega)
          simp [u, h1.1 (by omega), h1.2 (by omega), h2.1 (by omega), h2.2 (by omega)]
      rw [hrest, add_zero]
      have h2L : (⟨r - 1 + 1, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp; omega)
      simp [i0, il, u, show (⟨0, by omega⟩ : Fin (r + 1)) = 0 from rfl, h2L,
        (hmk 1 (by omega)).1 (by omega), (hmk 1 (by omega)).2 (by omega),
        (hmk (r - 1) (by omega)).1 (by omega), (hmk (r - 1) (by omega)).2 (by omega),
        h0_ne_last.symm]
  have hL_edge' : ∑ a : Fin s, ∑ i : Fin (r + 1),
      (if (doubleStarPathGraph r s t).Adj (.inr (.inl a)) (.inl i)
        then (u (.inr (.inl a)) - u (.inl i)) ^ 2 else 0) = (s : ℝ) * N ^ 2 :=
    (sum_sum_ite_adj_sq_comm _ _ _ _).trans hL_edge
  have hR_edge' : ∑ b : Fin t, ∑ i : Fin (r + 1),
      (if (doubleStarPathGraph r s t).Adj (.inr (.inr b)) (.inl i)
        then (u (.inr (.inr b)) - u (.inl i)) ^ 2 else 0) = (t : ℝ) * M ^ 2 :=
    (sum_sum_ite_adj_sq_comm _ _ _ _).trans hR_edge
  have htot : (1 / 2 : ℝ) * ∑ x, ∑ y,
      (if (doubleStarPathGraph r s t).Adj x y then (u x - u y) ^ 2 else 0) =
      (s : ℝ) * N ^ 2 + (t : ℝ) * M ^ 2 + if r = 1 then (M + N) ^ 2 else N ^ 2 + M ^ 2 := by
    simp_rw [Fintype.sum_sum_type, doubleStarPathGraph_adj_inl_inl, doubleStarPathGraph_adj_inr_inr,
      ite_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
    rw [sum_pathGraph_rayleigh_eq (fun i ↦ u (.inl i)), hP_edge, hL_edge, hR_edge,
      hL_edge', hR_edge']
    ring
  have hray := algebraicConnectivity_mul_sum_sq_le (doubleStarPathGraph r s t) hu0
  rw [htot] at hray
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hstrict :
      (s : ℝ) * N ^ 2 + (t : ℝ) * M ^ 2 + (if r = 1 then (M + N) ^ 2 else N ^ 2 + M ^ 2) <
        ((49 : ℝ) / 100) * ∑ x, u x ^ 2 := by
    rw [husq]; by_cases hr1 : r = 1
    · simp only [hr1, ↓reduceIte]
      have hst4 : (4 : ℝ) ≤ (s : ℝ) + (t : ℝ) := by exact_mod_cast (by omega : 4 ≤ s + t)
      have hprod : (s : ℝ) + (t : ℝ) - 1 ≤ (s : ℝ) * (t : ℝ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs_r) (sub_nonneg.mpr ht_r)]
      have hpoly : 0 < 180 * ((s : ℝ) + (t : ℝ) - 4) ^ 2 + 924 * ((s : ℝ) + (t : ℝ) - 4) + 138 :=
        by nlinarith
      have hid : 49 * ((1 + 4 * (s : ℝ)) * N ^ 2 + (1 + 4 * (t : ℝ)) * M ^ 2) -
          100 * ((s : ℝ) * N ^ 2 + (t : ℝ) * M ^ 2 + (M + N) ^ 2) =
          (384 * ((s : ℝ) + (t : ℝ)) + 376) * ((s : ℝ) * (t : ℝ)) -
            (204 * ((s : ℝ) + (t : ℝ)) ^ 2 + 508 * ((s : ℝ) + (t : ℝ)) + 302) := by
        simp only [M, N]; ring
      nlinarith
    · simp only [hr1, ↓reduceIte]
      have hN_pos : 0 < N := by positivity
      have hM_pos : 0 < M := by positivity
      nlinarith [sq_pos_of_pos hN_pos, sq_pos_of_pos hM_pos]
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hray hstrict) husq_pos.le

/-- For `k ≥ 2`, `s ≥ 1`, `t ≥ 1`, and `k + 1 + s + t ≥ 7`, the line graph of `T(k, s, t)`
satisfies `a(L(T(k, s, t))) < 49 / 100`. -/
theorem algebraicConnectivity_lineGraph_doubleStarPathGraph_lt {k s t : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 7 ≤ k + 1 + s + t) :
    (doubleStarPathGraph k s t).lineGraph.algebraicConnectivity < (49 : ℝ) / 100 := by
  rw [algebraicConnectivity_lineGraph_doubleStarPathGraph hk hs ht]
  exact algebraicConnectivity_doubleStarPathGraph_lt (by omega) hs ht (by omega)

end DoubleStarLineGraph

end Papers.arxiv_2308_06040
