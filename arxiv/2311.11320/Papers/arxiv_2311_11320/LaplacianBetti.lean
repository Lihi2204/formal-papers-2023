module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yumoto, Tatsuhiro Misumi, "Equivalence
   of lattice operators and graph matrices", arXiv:2311.11320 (v3),
   https://arxiv.org/abs/2311.11320v3, DOI: https://doi.org/10.1093/ptep/ptae009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11320.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Graph and Combinatorial Laplacians, Betti Numbers, and Lattice Boson Zero Modes

This module proves the graph-Laplacian factorization $L = D - A = B B^{\mathsf{T}}$, piecewise
entry formulas for combinatorial Laplacians, real and complex Laplacian Betti identities, the
sharp 2-complex Hodge 1-Laplacian repair together with a four-vertex diamond counterexample to
diagonal face-degree augmentation, all concrete four-vertex example matrices, and the massless
free lattice scalar boson zero-mode theorem from Jun Yumoto and Tatsuhiro Misumi, *"Equivalence
of lattice operators and graph matrices"* (`arXiv:2311.11320v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_11320.dirIncMatrix_mul_transpose_eq_lapMatrix`,
  `Papers.arxiv_2311_11320.faceCombLapMatrix_apply_of_isOriented`
- `Papers.arxiv_2311_11320.star_dotProduct_lapMatrix_mulVec_complex` (`_eq_sum_edgeFinset`),
  `Papers.arxiv_2311_11320.lapMatrix_complex_mulVec_eq_zero_iff_forall_adj`
- `Papers.arxiv_2311_11320.card_verts_sub_rank_lapMatrix` (`_complex`),
  `Papers.arxiv_2311_11320.card_edgeFinset_sub_rank_lapMatrix` (`_complex`),
  `Papers.arxiv_2311_11320.card_arcSet_sub_rank_edgeCombLapMatrix`
- `Papers.arxiv_2311_11320.ker_toLin'_hodgeCombLapMatrix`,
  `Papers.arxiv_2311_11320.finrank_ker_hodgeCombLapMatrix_add_rank`,
  `Papers.arxiv_2311_11320.card_arcSet_sub_rank_hodgeCombLapMatrix`
- `Papers.arxiv_2311_11320.fig1Graph`, `Papers.arxiv_2311_11320.fig2Digraph`,
  `Papers.arxiv_2311_11320.diamondDigraph`,
  `Papers.arxiv_2311_11320.five_sub_rank_hodgeCombLapMatrix_diamond`,
  `Papers.arxiv_2311_11320.five_sub_rank_faceCombLapMatrix_diamond`,
  `Papers.arxiv_2311_11320.finrank_ker_toLin'_latticeBosonOp`

## Source correspondence & errata

- `draft_lesson.tex`: Sec. 2.2 Defs. 4–11 & Eqs. (1)–(18);
  Sec. 3.1 Theorems 1 & 2, Eqs. (19)–(21) & Appendix A.1, Eqs. (A1)–(A4); Sec. 4.1 Theorem 7 &
  Eqs. (`\ref{eq:boson1}`), (`\ref{eq:boson2}`), and (51).
- `README.md#formalization-notes`: `hodgeCombLapMatrix` vs. `faceCombLapMatrix` on
  `diamondDigraph`.
-/

public section

namespace Papers.arxiv_2311_11320

open Finset Function Matrix
open scoped Matrix

/-! ### 1. Graph Laplacian Factorization and Combinatorial Laplacian Entries -/

section FactorizationAndEntries

variable {V : Type*}

/-- Factorization $B B^{\mathsf{T}} = L(G)$ for any orientation $D$ of a finite simple graph $G$. -/
theorem dirIncMatrix_mul_transpose_eq_lapMatrix [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (R : Type*) [CommRing R] :
    dirIncMatrix D R * (dirIncMatrix D R)ᵀ = G.lapMatrix R := by
  rw [dirIncMatrix_eq_submatrix_incMatrix hD.isLoopless R,
    ← hD.incMatrix_mul_transpose_eq_lapMatrix R]
  ext u v; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  have hsum : (∑ j : D.arcSet, D.incMatrix R u j.1 * D.incMatrix R v j.1) =
      ∑ p ∈ univ.filter (· ∈ D.arcSet), D.incMatrix R u p * D.incMatrix R v p :=
    (Finset.sum_subtype (univ.filter (· ∈ D.arcSet)) (fun _ ↦ by simp)
      (fun p ↦ D.incMatrix R u p * D.incMatrix R v p)).symm
  rw [hsum, Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ D.arcSet
  · simp [hp]
  · have hna : ¬ D.Adj p.1 p.2 := fun h ↦ hp (D.mem_arcSet_iff.mpr h)
    simp [hp, Digraph.incMatrix_apply, hna]
/-- Factorization $D_G - A_G = B B^{\mathsf{T}}$ for any orientation $D$ of $G$. -/
theorem degMatrix_sub_adjMatrix_eq_dirIncMatrix_mul_transpose [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (R : Type*) [CommRing R] :
    G.degMatrix R - G.adjMatrix R = dirIncMatrix D R * (dirIncMatrix D R)ᵀ :=
  (dirIncMatrix_mul_transpose_eq_lapMatrix hD R).symm

/-- Four-term endpoint-incidence formula for entries of `edgeCombLapMatrix D R`. -/
theorem edgeCombLapMatrix_apply [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [CommRing R] (e₁ e₂ : D.arcSet) :
    edgeCombLapMatrix D R e₁ e₂ =
      (if e₁.1.2 = e₂.1.2 then 1 else 0) - (if e₁.1.2 = e₂.1.1 then 1 else 0) -
        (if e₁.1.1 = e₂.1.2 then 1 else 0) + (if e₁.1.1 = e₂.1.1 then 1 else 0) := by
  rw [edgeCombLapMatrix_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dirIncMatrix_apply]
  have hexp (v : V) :
      ((if v = e₁.1.2 then (1 : R) else 0) - (if v = e₁.1.1 then 1 else 0)) *
        ((if v = e₂.1.2 then 1 else 0) - (if v = e₂.1.1 then 1 else 0)) =
      (if v = e₁.1.2 then if e₁.1.2 = e₂.1.2 then 1 else 0 else 0) -
        (if v = e₁.1.2 then if e₁.1.2 = e₂.1.1 then 1 else 0 else 0) -
        (if v = e₁.1.1 then if e₁.1.1 = e₂.1.2 then 1 else 0 else 0) +
        (if v = e₁.1.1 then if e₁.1.1 = e₂.1.1 then 1 else 0 else 0) := by
    by_cases h1 : v = e₁.1.2 <;> by_cases h2 : v = e₁.1.1 <;>
      by_cases h3 : v = e₂.1.2 <;> by_cases h4 : v = e₂.1.1 <;> simp_all
  simp_rw [hexp, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- On a loopless finite digraph, every diagonal entry of `edgeCombLapMatrix D R` equals $2$. -/
@[simp] theorem edgeCombLapMatrix_apply_self_of_isLoopless [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) (R : Type*) [CommRing R] (e : D.arcSet) :
    edgeCombLapMatrix D R e e = 2 := by
  have hne : e.1.1 ≠ e.1.2 := hD.ne_of_adj (D.mem_arcSet_iff.mp e.2)
  rw [edgeCombLapMatrix_apply]; simp [hne, hne.symm]; norm_num

/-- Piecewise entry formula for `faceCombLapMatrix D degF R` on an oriented digraph. -/
theorem faceCombLapMatrix_apply_of_isOriented [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (degF : D.arcSet → ℕ) (R : Type*) [CommRing R] (e₁ e₂ : D.arcSet) :
    faceCombLapMatrix D degF R e₁ e₂ =
      if e₁ = e₂ then 2 + (degF e₁ : R)
      else if e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 then 1
      else if e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 then -1 else 0 := by
  have hadj1 := D.mem_arcSet_iff.mp e₁.2; have hadj2 := D.mem_arcSet_iff.mp e₂.2
  have hloop1 := hD.isLoopless.ne_of_adj hadj1; have hloop2 := hD.isLoopless.ne_of_adj hadj2
  by_cases heq : e₁ = e₂
  · subst heq
    simp [faceCombLapMatrix_def, edgeCombLapMatrix_apply_self_of_isLoopless hD.isLoopless]
  · simp only [heq, ↓reduceIte, faceCombLapMatrix_def, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ heq, add_zero, edgeCombLapMatrix_apply]
    by_cases hsame : e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2
    · simp only [hsame, ↓reduceIte]; rcases hsame with h11 | h22
      · simp [h11, show e₁.1.2 ≠ e₂.1.2 from fun h ↦ heq (Subtype.ext (Prod.ext h11 h)),
          show e₁.1.2 ≠ e₂.1.1 from fun h ↦ hloop1 (h11.trans h.symm), hloop2]
      · simp [h22, show e₁.1.1 ≠ e₂.1.1 from fun h ↦ heq (Subtype.ext (Prod.ext h h22)),
          show e₁.1.1 ≠ e₂.1.2 from fun h ↦ hloop1 (h.trans h22.symm), hloop2.symm]
    · simp only [hsame, ↓reduceIte]
      by_cases hopp : e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1
      · simp only [hopp, ↓reduceIte]; rcases hopp with h12 | h21
        · simp [h12, show e₁.1.2 ≠ e₂.1.1 from fun h ↦ hD.not_adj_symm hadj1 (h12 ▸ h ▸ hadj2),
            show e₁.1.2 ≠ e₂.1.2 from fun h ↦ hloop1 (h12.trans h.symm), hloop2.symm]
        · simp [h21, show e₁.1.1 ≠ e₂.1.2 from fun h ↦ hD.not_adj_symm hadj1 (h ▸ h21 ▸ hadj2),
            show e₁.1.1 ≠ e₂.1.1 from fun h ↦ hloop1 (h.trans h21.symm), hloop2]
      · simp only [hopp, ↓reduceIte]; push Not at hsame hopp
        simp [hsame.1, hsame.2, hopp.1, hopp.2]

end FactorizationAndEntries

/-! ### 2. Graph Laplacian Dirichlet Energy and Real/Complex Betti Theorems -/

section GraphLaplacianBetti

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sum_ite_adj_eq_two_nsmul_sum_edgeFinset {M : Type*} [AddCommMonoid M]
    (g : Sym2 V → M) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) = 2 • ∑ e ∈ G.edgeFinset, g e := by
  classical
  have hpair : ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) =
      ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact (Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, d.adj⟩)
      (fun _ _ _ _ h ↦ SimpleGraph.Dart.ext _ _ (Prod.ext (congrArg Prod.fst h)
        (congrArg Prod.snd h)))
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm
  rw [hpair, ← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) (t := G.edgeFinset)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.sum_congr rfl (fun d hd ↦ congrArg g (Finset.mem_filter.mp hd).2), Finset.sum_const,
    G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
/-- Euler-Poincaré relation $\beta_1(G) + |V| = |E(G)| + \beta_0(G)$ for a finite simple graph. -/
theorem cyclomaticNumber_add_card_verts_eq_card_edgeFinset_add_bettiZero :
    G.cyclomaticNumber + Fintype.card V = G.edgeFinset.card + bettiZero G := by
  rw [bettiZero_def]; exact G.cyclomaticNumber_add_card_verts

variable [DecidableEq V]

/-- Complex Dirichlet energy over ordered adjacent vertex pairs. -/
theorem star_dotProduct_lapMatrix_mulVec_complex (v : V → ℂ) :
    star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ v) = (∑ i : V, ∑ j : V,
      if G.Adj i j then ((Complex.normSq (v i - v j) : ℝ) : ℂ) else 0) / 2 := by
  have h1 : star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ v) =
      ∑ i : V, ∑ j : V, if G.Adj i j then star (v i) * (v i - v j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [G.lapMatrix_mulVec_apply', Finset.mul_sum, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  have h2 : (∑ i : V, ∑ j : V, if G.Adj i j then star (v i) * (v i - v j) else 0) =
      ∑ i : V, ∑ j : V, if G.Adj i j then star (v j) * (v j - v i) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      if_congr (G.adj_comm j i) rfl rfl
  rw [h1, ← add_self_div_two (∑ i : V, ∑ j : V, _)]; conv_lhs => enter [1, 2]; rw [h2]
  rw [← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  · ring
/-- Complex Dirichlet energy summed over unordered edges $\{i, j\} \in E(G)$. -/
theorem star_dotProduct_lapMatrix_mulVec_complex_eq_sum_edgeFinset (v : V → ℂ) :
    star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ v) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ ((Complex.normSq (v i - v j) : ℝ) : ℂ),
        fun i j ↦ by simp only; rw [← neg_sub, Complex.normSq_neg]⟩ e := by
  let g : Sym2 V → ℂ := Sym2.lift ⟨fun i j ↦ ((Complex.normSq (v i - v j) : ℝ) : ℂ),
    fun i j ↦ by simp only; rw [← neg_sub, Complex.normSq_neg]⟩
  rw [star_dotProduct_lapMatrix_mulVec_complex G v]
  change (∑ i : V, ∑ j : V, if G.Adj i j then g s(i, j) else 0) / 2 = ∑ e ∈ G.edgeFinset, g e
  rw [sum_ite_adj_eq_two_nsmul_sum_edgeFinset G g, nsmul_eq_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- Complex Laplacian zero-mode characterization: $L(G) v = 0 \iff \forall i \sim j,\ v_i = v_j$. -/
theorem lapMatrix_complex_mulVec_eq_zero_iff_forall_adj (v : V → ℂ) :
    G.lapMatrix ℂ *ᵥ v = 0 ↔ ∀ i j : V, G.Adj i j → v i = v j := by
  refine ⟨fun hv i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hdot : star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [star_dotProduct_lapMatrix_mulVec_complex G v] at hdot
    have hcast : (∑ a : V, ∑ b : V,
        if G.Adj a b then ((Complex.normSq (v a - v b) : ℝ) : ℂ) else 0) =
        ((∑ a : V, ∑ b : V, if G.Adj a b then Complex.normSq (v a - v b) else 0 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    have hsum0 : (∑ a : V, ∑ b : V, if G.Adj a b then Complex.normSq (v a - v b) else 0) = 0 :=
      Complex.ofReal_eq_zero.mp (div_eq_zero_iff.mp (hcast ▸ hdot) |>.resolve_right two_ne_zero)
    have hnn (a b : V) : 0 ≤ (if G.Adj a b then Complex.normSq (v a - v b) else 0) := by
      split_ifs; exacts [Complex.normSq_nonneg _, le_rfl]
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hnn a b).mp hsum0 i (mem_univ i)
    simpa [hij, sub_eq_zero] using
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn i b).mp hrow0 j (mem_univ j)
  · ext i; rw [Pi.zero_apply, G.lapMatrix_mulVec_apply']
    exact Finset.sum_eq_zero fun j hj ↦ by rw [h i j ((G.mem_neighborFinset i j).mp hj), sub_self]

/-- Scalar extension of `G.lapMatrix ℝ` along $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
theorem map_ofRealHom_lapMatrix : (G.lapMatrix ℝ).map Complex.ofRealHom = G.lapMatrix ℂ := by
  ext i j; simp only [Matrix.map_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, map_sub]
  split_ifs <;> simp
/-- Equality of complex and real graph Laplacian ranks. -/
theorem rank_lapMatrix_complex_eq_rank_lapMatrix_real :
    (G.lapMatrix ℂ).rank = (G.lapMatrix ℝ).rank := by
  rw [← map_ofRealHom_lapMatrix G, Matrix.rank_map (G.lapMatrix ℝ) Complex.ofRealHom]
/-- Kernel dimension of the real graph Laplacian: $\dim_{\mathbb{R}} \ker(L(G)) = \beta_0(G)$. -/
theorem finrank_ker_toLin'_lapMatrix :
    Module.finrank ℝ (Matrix.toLin' (G.lapMatrix ℝ)).ker = bettiZero G := by
  classical
  rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
    bettiZero_eq_card_connectedComponent]
/-- Rank-nullity for `G.lapMatrix ℝ`: $\mathrm{rank}_{\mathbb{R}}(L(G)) + \beta_0(G) = |V|$. -/
theorem rank_lapMatrix_add_bettiZero : (G.lapMatrix ℝ).rank + bettiZero G = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (G.lapMatrix ℝ))
  rwa [Module.finrank_fintype_fun_eq_card, finrank_ker_toLin'_lapMatrix G] at h
/-- Zeroth Betti identity over $\mathbb{R}$. -/
theorem card_verts_sub_rank_lapMatrix : Fintype.card V - (G.lapMatrix ℝ).rank = bettiZero G := by
  have h := rank_lapMatrix_add_bettiZero G; omega
/-- Additive first Betti identity: $\mathrm{rank}_{\mathbb{R}}(L(G)) + \beta_1(G) = |E(G)|$. -/
theorem rank_lapMatrix_add_cyclomaticNumber :
    (G.lapMatrix ℝ).rank + G.cyclomaticNumber = G.edgeFinset.card := by
  have h1 := rank_lapMatrix_add_bettiZero G
  have h2 := cyclomaticNumber_add_card_verts_eq_card_edgeFinset_add_bettiZero G; omega
/-- First Betti identity over $\mathbb{R}$. -/
theorem card_edgeFinset_sub_rank_lapMatrix :
    G.edgeFinset.card - (G.lapMatrix ℝ).rank = G.cyclomaticNumber := by
  have h := rank_lapMatrix_add_cyclomaticNumber G; omega
/-- Kernel dimension of the complex graph Laplacian: $\dim_{\mathbb{C}} \ker(L(G)) = \beta_0(G)$. -/
theorem finrank_ker_toLin'_lapMatrix_complex :
    Module.finrank ℂ (Matrix.toLin' (G.lapMatrix ℂ)).ker = bettiZero G := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (G.lapMatrix ℂ))
  have hr : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (G.lapMatrix ℂ))) =
      (G.lapMatrix ℂ).rank := rfl
  rw [Module.finrank_fintype_fun_eq_card, hr, rank_lapMatrix_complex_eq_rank_lapMatrix_real G] at h1
  have h2 := rank_lapMatrix_add_bettiZero G; omega
/-- Zeroth Betti identity over $\mathbb{C}$. -/
theorem card_verts_sub_rank_lapMatrix_complex :
    Fintype.card V - (G.lapMatrix ℂ).rank = bettiZero G := by
  rw [rank_lapMatrix_complex_eq_rank_lapMatrix_real G, card_verts_sub_rank_lapMatrix G]
/-- First Betti identity over $\mathbb{C}$. -/
theorem card_edgeFinset_sub_rank_lapMatrix_complex :
    G.edgeFinset.card - (G.lapMatrix ℂ).rank = G.cyclomaticNumber := by
  rw [rank_lapMatrix_complex_eq_rank_lapMatrix_real G, card_edgeFinset_sub_rank_lapMatrix G]
/-- Connected specialization: $\dim_{\mathbb{R}} \ker(L(G)) = 1$. -/
theorem finrank_ker_toLin'_lapMatrix_of_connected (hG : G.Connected) :
    Module.finrank ℝ (Matrix.toLin' (G.lapMatrix ℝ)).ker = 1 := by
  rw [finrank_ker_toLin'_lapMatrix G, bettiZero_eq_one_of_connected hG]
/-- Connected specialization: $\dim_{\mathbb{C}} \ker(L(G)) = 1$. -/
theorem finrank_ker_toLin'_lapMatrix_complex_of_connected (hG : G.Connected) :
    Module.finrank ℂ (Matrix.toLin' (G.lapMatrix ℂ)).ker = 1 := by
  rw [finrank_ker_toLin'_lapMatrix_complex G, bettiZero_eq_one_of_connected hG]
/-- Connected specialization: $\mathrm{rank}_{\mathbb{R}}(L(G)) = |V| - 1$. -/
theorem rank_lapMatrix_of_connected (hG : G.Connected) :
    (G.lapMatrix ℝ).rank = Fintype.card V - 1 := by
  have h := rank_lapMatrix_add_bettiZero G; rw [bettiZero_eq_one_of_connected hG] at h; omega
/-- Connected specialization: $\mathrm{rank}_{\mathbb{C}}(L(G)) = |V| - 1$. -/
theorem rank_lapMatrix_complex_of_connected (hG : G.Connected) :
    (G.lapMatrix ℂ).rank = Fintype.card V - 1 := by
  rw [rank_lapMatrix_complex_eq_rank_lapMatrix_real G, rank_lapMatrix_of_connected G hG]

end GraphLaplacianBetti

/-! ### 3. Combinatorial Laplacian Betti Theorem and Sharp 2-Complex Hodge Repair -/

section CombinatorialAndHodgeBetti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The kernel of `edgeCombLapMatrix D ℝ` equals the kernel of `dirIncMatrix D ℝ`. -/
theorem ker_toLin'_edgeCombLapMatrix (D : Digraph V) [DecidableRel D.Adj] :
    LinearMap.ker (Matrix.toLin' (edgeCombLapMatrix D ℝ)) =
      LinearMap.ker (Matrix.toLin' (dirIncMatrix D ℝ)) := by
  rw [edgeCombLapMatrix_def]; exact Matrix.ker_mulVecLin_transpose_mul_self (dirIncMatrix D ℝ)
/-- The rank of `edgeCombLapMatrix D ℝ` equals the rank of `dirIncMatrix D ℝ`. -/
theorem rank_edgeCombLapMatrix (D : Digraph V) [DecidableRel D.Adj] :
    (edgeCombLapMatrix D ℝ).rank = (dirIncMatrix D ℝ).rank := by
  rw [edgeCombLapMatrix_def]; exact Matrix.rank_transpose_mul_self (dirIncMatrix D ℝ)
/-- For any orientation $D$ of $G$, `(dirIncMatrix D ℝ).rank = (G.lapMatrix ℝ).rank`. -/
theorem rank_dirIncMatrix_eq_rank_lapMatrix {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    (dirIncMatrix D ℝ).rank = (G.lapMatrix ℝ).rank := by
  rw [← dirIncMatrix_mul_transpose_eq_lapMatrix hD ℝ, Matrix.rank_self_mul_transpose]
/-- For any orientation $D$ of $G$, $\mathrm{rank}(L_1) + \beta_1(G) = |E(D)|$. -/
theorem rank_edgeCombLapMatrix_add_cyclomaticNumber {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    (edgeCombLapMatrix D ℝ).rank + G.cyclomaticNumber = Fintype.card D.arcSet := by
  rw [rank_edgeCombLapMatrix D, rank_dirIncMatrix_eq_rank_lapMatrix hD,
    rank_lapMatrix_add_cyclomaticNumber G, card_arcSet D, hD.arcCount_eq_card_edgeFinset]
/-- First Betti identity for `edgeCombLapMatrix`: $|E(D)| - \mathrm{rank}(L_1) = \beta_1(G)$. -/
theorem card_arcSet_sub_rank_edgeCombLapMatrix {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    Fintype.card D.arcSet - (edgeCombLapMatrix D ℝ).rank = G.cyclomaticNumber := by
  have h := rank_edgeCombLapMatrix_add_cyclomaticNumber hD; omega
/-- Kernel dimension for `edgeCombLapMatrix`: $\dim_{\mathbb{R}} \ker(L_1) = \beta_1(G)$. -/
theorem finrank_ker_toLin'_edgeCombLapMatrix {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    Module.finrank ℝ (Matrix.toLin' (edgeCombLapMatrix D ℝ)).ker = G.cyclomaticNumber := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (edgeCombLapMatrix D ℝ))
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.toLin' (edgeCombLapMatrix D ℝ))) =
      (edgeCombLapMatrix D ℝ).rank := rfl
  rw [Module.finrank_fintype_fun_eq_card, hr] at h1
  have h2 := rank_edgeCombLapMatrix_add_cyclomaticNumber hD; omega

/-- Quadratic form of `hodgeCombLapMatrix`. -/
theorem dotProduct_hodgeCombLapMatrix_mulVec {F : Type*} [Fintype F]
    (D : Digraph V) [DecidableRel D.Adj] (B₂ : Matrix D.arcSet F ℝ) (x : D.arcSet → ℝ) :
    x ⬝ᵥ (hodgeCombLapMatrix D B₂ *ᵥ x) =
      (dirIncMatrix D ℝ *ᵥ x) ⬝ᵥ (dirIncMatrix D ℝ *ᵥ x) + (B₂ᵀ *ᵥ x) ⬝ᵥ (B₂ᵀ *ᵥ x) := by
  have h1 : x ⬝ᵥ (edgeCombLapMatrix D ℝ *ᵥ x) =
      (dirIncMatrix D ℝ *ᵥ x) ⬝ᵥ (dirIncMatrix D ℝ *ᵥ x) := by
    rw [edgeCombLapMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have h2 : x ⬝ᵥ ((B₂ * B₂ᵀ) *ᵥ x) = (B₂ᵀ *ᵥ x) ⬝ᵥ (B₂ᵀ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.transpose_transpose]
  rw [hodgeCombLapMatrix_def, Matrix.add_mulVec, dotProduct_add, h1, h2]
/-- Harmonic 1-cochain decomposition:
$\ker(B_1^{\mathsf{T}} B_1 + B_2 B_2^{\mathsf{T}}) = \ker(B_1) \cap \ker(B_2^{\mathsf{T}})$. -/
theorem ker_toLin'_hodgeCombLapMatrix {F : Type*} [Fintype F]
    (D : Digraph V) [DecidableRel D.Adj] (B₂ : Matrix D.arcSet F ℝ) :
    LinearMap.ker (Matrix.toLin' (hodgeCombLapMatrix D B₂)) =
      LinearMap.ker (Matrix.toLin' (dirIncMatrix D ℝ)) ⊓ LinearMap.ker (Matrix.toLin' B₂ᵀ) := by
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.toLin'_apply]
  refine ⟨fun hx ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · have hdot : x ⬝ᵥ (hodgeCombLapMatrix D B₂ *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [dotProduct_hodgeCombLapMatrix_mulVec] at hdot
    have hnn1 : 0 ≤ (dirIncMatrix D ℝ *ᵥ x) ⬝ᵥ (dirIncMatrix D ℝ *ᵥ x) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hnn2 : 0 ≤ (B₂ᵀ *ᵥ x) ⬝ᵥ (B₂ᵀ *ᵥ x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact ⟨dotProduct_self_eq_zero.mp (by linarith), dotProduct_self_eq_zero.mp (by linarith)⟩
  · rw [hodgeCombLapMatrix_def, edgeCombLapMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hx1, hx2, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
/-- Under the cellular chain-complex condition $B_1 B_2 = 0$, $\mathrm{im}(B_2) \le \ker(B_1)$. -/
theorem range_toLin'_le_ker_dirIncMatrix {F : Type*} [Fintype F] [DecidableEq F]
    (D : Digraph V) [DecidableRel D.Adj] {B₂ : Matrix D.arcSet F ℝ}
    (hchain : dirIncMatrix D ℝ * B₂ = 0) :
    LinearMap.range (Matrix.toLin' B₂) ≤ LinearMap.ker (Matrix.toLin' (dirIncMatrix D ℝ)) := by
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hchain,
    Matrix.zero_mulVec]
/-- Sharp Hodge dimension formula for a 2-complex satisfying $B_1 B_2 = 0$. -/
theorem finrank_ker_hodgeCombLapMatrix_add_rank {F : Type*} [Fintype F]
    (D : Digraph V) [DecidableRel D.Adj] {B₂ : Matrix D.arcSet F ℝ}
    (hchain : dirIncMatrix D ℝ * B₂ = 0) :
    Module.finrank ℝ (Matrix.toLin' (hodgeCombLapMatrix D B₂)).ker + B₂.rank =
      Module.finrank ℝ (Matrix.toLin' (dirIncMatrix D ℝ)).ker := by
  classical
  let K₁ := LinearMap.ker (Matrix.toLin' (dirIncMatrix D ℝ))
  let Φ : K₁ →ₗ[ℝ] (F → ℝ) := (Matrix.toLin' B₂ᵀ).domRestrict K₁
  have hker : LinearMap.ker Φ ≃ₗ[ℝ] (Matrix.toLin' (hodgeCombLapMatrix D B₂)).ker :=
    { toFun := fun u ↦ ⟨u.1.1, (Submodule.ext_iff.mp (ker_toLin'_hodgeCombLapMatrix D B₂)
        u.1.1).mpr ⟨u.1.2, LinearMap.mem_ker.mp u.2⟩⟩
      invFun := fun v ↦
        have hv := (Submodule.ext_iff.mp (ker_toLin'_hodgeCombLapMatrix D B₂) v.1).mp v.2
        ⟨⟨v.1, hv.1⟩, LinearMap.mem_ker.mpr hv.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hr1 : B₂.rank ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    have hm := Submodule.finrank_mono (show LinearMap.range (Matrix.toLin' (B₂ᵀ * B₂)) ≤
        LinearMap.range Φ from fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨⟨B₂ *ᵥ w,
          range_toLin'_le_ker_dirIncMatrix D hchain ⟨w, rfl⟩⟩, by simp [Φ, Matrix.mulVec_mulVec]⟩)
    rwa [show Module.finrank ℝ (LinearMap.range (Matrix.toLin' (B₂ᵀ * B₂))) = (B₂ᵀ * B₂).rank
      from rfl, Matrix.rank_transpose_mul_self] at hm
  have hr2 : Module.finrank ℝ (LinearMap.range Φ) ≤ B₂.rank := by
    have hm := Submodule.finrank_mono (show LinearMap.range Φ ≤ LinearMap.range (Matrix.toLin' B₂ᵀ)
      from fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨u.1, rfl⟩)
    rwa [show Module.finrank ℝ (LinearMap.range (Matrix.toLin' B₂ᵀ)) = B₂ᵀ.rank from rfl,
      Matrix.rank_transpose] at hm
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rwa [le_antisymm hr2 hr1, hker.finrank_eq, add_comm] at hrn
private lemma rank_hodge_add_finrank_ker {F : Type*} [Fintype F]
    (D : Digraph V) [DecidableRel D.Adj] (B₂ : Matrix D.arcSet F ℝ) :
    (hodgeCombLapMatrix D B₂).rank +
      Module.finrank ℝ (Matrix.toLin' (hodgeCombLapMatrix D B₂)).ker = Fintype.card D.arcSet := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (hodgeCombLapMatrix D B₂))
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.toLin' (hodgeCombLapMatrix D B₂))) =
      (hodgeCombLapMatrix D B₂).rank := rfl
  rwa [Module.finrank_fintype_fun_eq_card, hr] at hrn
/-- Cellular 1-homology identity for `hodgeCombLapMatrix` when $B_1 B_2 = 0$. -/
theorem card_arcSet_sub_rank_hodgeCombLapMatrix_eq_finrank_quotient {F : Type*} [Fintype F]
    [DecidableEq F] (D : Digraph V) [DecidableRel D.Adj] {B₂ : Matrix D.arcSet F ℝ}
    (hchain : dirIncMatrix D ℝ * B₂ = 0) :
    Fintype.card D.arcSet - (hodgeCombLapMatrix D B₂).rank =
      Module.finrank ℝ ((Matrix.toLin' (dirIncMatrix D ℝ)).ker ⧸
        (LinearMap.range (Matrix.toLin' B₂)).comap
          (Matrix.toLin' (dirIncMatrix D ℝ)).ker.subtype) := by
  let K₁ := (Matrix.toLin' (dirIncMatrix D ℝ)).ker
  let W := (LinearMap.range (Matrix.toLin' B₂)).comap K₁.subtype
  have hW : Module.finrank ℝ W = B₂.rank := by
    have hle : LinearMap.range (Matrix.toLin' B₂) ≤ LinearMap.range K₁.subtype := by
      rw [Submodule.range_subtype]; exact range_toLin'_le_ker_dirIncMatrix D hchain
    have heq := (W.equivMapOfInjective K₁.subtype K₁.injective_subtype).finrank_eq
    rwa [Submodule.map_comap_eq_of_le hle] at heq
  have hq := Submodule.finrank_quotient_add_finrank W; rw [hW] at hq
  have hk := finrank_ker_hodgeCombLapMatrix_add_rank D hchain
  have hrn := rank_hodge_add_finrank_ker D B₂; dsimp only [K₁, W] at hq; omega
/-- Orientation Betti formula for `hodgeCombLapMatrix`: $\mathrm{rank}(B_2) \le \beta_1(G)$ and
$|E(D)| - \mathrm{rank}(B_1^{\mathsf{T}} B_1 + B_2 B_2^{\mathsf{T}}) = \beta_1(G) -
\mathrm{rank}(B_2)$. -/
theorem card_arcSet_sub_rank_hodgeCombLapMatrix {F : Type*} [Fintype F]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) {B₂ : Matrix D.arcSet F ℝ} (hchain : dirIncMatrix D ℝ * B₂ = 0) :
    B₂.rank ≤ G.cyclomaticNumber ∧
      Fintype.card D.arcSet - (hodgeCombLapMatrix D B₂).rank = G.cyclomaticNumber - B₂.rank := by
  have hk := finrank_ker_hodgeCombLapMatrix_add_rank D hchain
  rw [← ker_toLin'_edgeCombLapMatrix D, finrank_ker_toLin'_edgeCombLapMatrix hD] at hk
  have hrn := rank_hodge_add_finrank_ker D B₂; omega

end CombinatorialAndHodgeBetti

/-! ### 4. Concrete Four-Vertex Examples and Diamond Counterexample -/

section FourVertexExamplesAndCounterexample

/-- Four-vertex example digraph on `Fin 4` with directed arcs $(0, 1), (0, 2), (0, 3), (2, 3)$. -/
def fig2Digraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3)
@[simp] theorem fig2Digraph_adj {i j : Fin 4} : fig2Digraph.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by rfl
/-- Decidable adjacency instance for `fig2Digraph`. -/
instance instDecidableRelFig2DigraphAdj : DecidableRel fig2Digraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
    (i = 2 ∧ j = 3)))
/-- Four-vertex undirected example graph on `Fin 4` underlying `fig2Digraph`. -/
def fig1Graph : SimpleGraph (Fin 4) where
  Adj i j := fig2Digraph.Adj i j ∨ fig2Digraph.Adj j i
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨by decide⟩
@[simp] theorem fig1Graph_adj {i j : Fin 4} :
    fig1Graph.Adj i j ↔ fig2Digraph.Adj i j ∨ fig2Digraph.Adj j i := by rfl
/-- Decidable adjacency instance for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable (fig2Digraph.Adj i j ∨ fig2Digraph.Adj j i))
/-- `fig1Graph` is connected. -/
theorem connected_fig1Graph : fig1Graph.Connected := by
  have h0 (v : Fin 4) : fig1Graph.Reachable 0 v := by
    fin_cases v; exacts [.refl 0, SimpleGraph.Adj.reachable (by decide),
      SimpleGraph.Adj.reachable (by decide), SimpleGraph.Adj.reachable (by decide)]
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
/-- `fig2Digraph` is an orientation of `fig1Graph`. -/
theorem isOrientationOf_fig2Digraph_fig1Graph : fig2Digraph.IsOrientationOf fig1Graph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  exact ⟨by ext i j; change (fig2Digraph.Adj i j ∧ fig2Digraph.Adj j i) ↔ False; revert i j; decide,
    by ext i j; rfl⟩
/-- `fig1Graph` has cyclomatic number $\beta_1 = 1$. -/
theorem cyclomaticNumber_fig1Graph : fig1Graph.cyclomaticNumber = 1 := by
  have hc : fig1Graph.edgeFinset.card = 4 := by decide
  rw [connected_fig1Graph.cyclomaticNumber_eq, hc, Fintype.card_fin]

/-- Degree matrix of `fig1Graph`. -/
theorem degMatrix_fig1Graph : fig1Graph.degMatrix ℤ =
    ![![3, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Directed in-degree matrix of `fig2Digraph`. -/
theorem inDegMatrix_fig2Digraph : inDegMatrix fig2Digraph ℤ =
    ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 2]] := by
  ext i j; rw [inDegMatrix_apply, Digraph.inDegree_eq_card_filter]
  fin_cases i <;> fin_cases j <;> decide
/-- Unweighted adjacency matrix of `fig1Graph`. -/
theorem adjMatrix_fig1Graph : fig1Graph.adjMatrix ℤ =
    ![![0, 1, 1, 1], ![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Graph Laplacian matrix of `fig1Graph`. -/
theorem lapMatrix_fig1Graph : fig1Graph.lapMatrix ℤ =
    ![![3, -1, -1, -1], ![-1, 1, 0, 0], ![-1, 0, 2, -1], ![-1, 0, -1, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Anti-symmetrized adjacency matrix of `fig2Digraph`. -/
theorem antiSymmAdjMatrix_fig2Digraph : antiSymmAdjMatrix fig2Digraph ℤ =
    ![![0, 1, 1, 1], ![-1, 0, 0, 0], ![-1, 0, 0, 1], ![-1, 0, -1, 0]] := by
  ext i j; rw [antiSymmAdjMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
/-- Enumeration of the four undirected edges of `fig1Graph`. -/
def fig1EdgeEquiv : Fin 4 ≃ fig1Graph.edgeSet where
  toFun | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 2), by decide⟩
        | 2 => ⟨s(0, 3), by decide⟩ | 3 => ⟨s(2, 3), by decide⟩
  invFun e := if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else if e.1 = s(0, 3) then 2
    else 3
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨e, he⟩ ↦ by revert e he; decide
/-- Undirected $4 \times 4$ incidence matrix of `fig1Graph`. -/
theorem submatrix_edgeIncMatrix_fig1Graph : (edgeIncMatrix fig1Graph ℤ).submatrix id fig1EdgeEquiv =
    ![![1, 1, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]] := by
  ext i j; rw [Matrix.submatrix_apply, edgeIncMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
/-- Enumeration of the four directed arcs of `fig2Digraph` in incidence-matrix column order. -/
def fig2IncArcEquiv : Fin 4 ≃ fig2Digraph.arcSet where
  toFun | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩
        | 2 => ⟨(0, 3), by decide⟩ | 3 => ⟨(2, 3), by decide⟩
  invFun e := if e.1 = (0, 1) then 0 else if e.1 = (0, 2) then 1 else if e.1 = (0, 3) then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨⟨i, j⟩, he⟩ ↦ by revert i j he; decide
/-- Directed $4 \times 4$ incidence matrix of `fig2Digraph`. -/
theorem submatrix_dirIncMatrix_fig2Digraph :
    (dirIncMatrix fig2Digraph ℤ).submatrix id fig2IncArcEquiv =
      ![![-1, -1, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 1]] := by
  ext i j; rw [Matrix.submatrix_apply, dirIncMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
/-- Four-vertex edge-weight matrix and weighted digraph supported on `fig3Weight i j ≠ 0`. -/
def fig3Weight : Fin 4 → Fin 4 → ℤ :=
  ![![0, 1, 0, -1], ![-4, 0, 2, 0], ![0, 0, 0, 0], ![3, 0, -2, 0]]
/-- Four-vertex weighted example digraph. -/
def fig3Digraph : Digraph (Fin 4) where Adj i j := fig3Weight i j ≠ 0
@[simp] theorem fig3Digraph_adj {i j : Fin 4} : fig3Digraph.Adj i j ↔ fig3Weight i j ≠ 0 := by rfl
/-- Decidable adjacency instance for `fig3Digraph`. -/
instance instDecidableRelFig3DigraphAdj : DecidableRel fig3Digraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (fig3Weight i j ≠ 0))
/-- Weighted adjacency matrix of `fig3Digraph`. -/
theorem weightedAdjMatrix_fig3Digraph : weightedAdjMatrix fig3Digraph fig3Weight =
    ![![0, 1, 0, -1], ![-4, 0, 2, 0], ![0, 0, 0, 0], ![3, 0, -2, 0]] := by
  ext i j; rw [weightedAdjMatrix_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Enumeration of the four directed arcs of `fig2Digraph` as $((0, 1), (0, 2), (2, 3), (0, 3))$. -/
def fig2ArcEquiv : Fin 4 ≃ fig2Digraph.arcSet where
  toFun | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩
        | 2 => ⟨(2, 3), by decide⟩ | 3 => ⟨(0, 3), by decide⟩
  invFun e := if e.1 = (0, 1) then 0 else if e.1 = (0, 2) then 1 else if e.1 = (2, 3) then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨⟨i, j⟩, he⟩ ↦ by revert i j he; decide
/-- Face-degree function on `fig2Digraph`: $1$ on triangle $(0, 2, 3)$ and $0$ on $(0, 1)$. -/
def fig2FaceDeg (e : fig2Digraph.arcSet) : ℕ := if e.1 = (0, 1) then 0 else 1
@[simp] theorem fig2FaceDeg_apply (e : fig2Digraph.arcSet) :
    fig2FaceDeg e = if e.1 = (0, 1) then 0 else 1 := by rfl
/-- Explicit $4 \times 4$ combinatorial Laplacian matrix of `fig2Digraph` with filled triangle. -/
def fig2CombLapWithFace : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![2, 1, 0, 1], ![1, 3, -1, 1], ![0, -1, 3, 1], ![1, 1, 1, 3]]
theorem fig2CombLapWithFace_def :
    fig2CombLapWithFace = ![![2, 1, 0, 1], ![1, 3, -1, 1], ![0, -1, 3, 1], ![1, 1, 1, 3]] := by rfl
/-- Explicit $4 \times 4$ combinatorial Laplacian matrix of `fig2Digraph` without a face. -/
def fig2CombLapWithHole : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![2, 1, 0, 1], ![1, 2, -1, 1], ![0, -1, 2, 1], ![1, 1, 1, 2]]
theorem fig2CombLapWithHole_def :
    fig2CombLapWithHole = ![![2, 1, 0, 1], ![1, 2, -1, 1], ![0, -1, 2, 1], ![1, 1, 1, 2]] := by rfl
/-- Reindexing `faceCombLapMatrix fig2Digraph fig2FaceDeg ℝ` yields `fig2CombLapWithFace`. -/
theorem submatrix_faceCombLapMatrix_fig2Digraph :
    (faceCombLapMatrix fig2Digraph fig2FaceDeg ℝ).submatrix fig2ArcEquiv fig2ArcEquiv =
      fig2CombLapWithFace := by
  ext i j; rw [Matrix.submatrix_apply, faceCombLapMatrix_def, Matrix.add_apply,
    edgeCombLapMatrix_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [fig2ArcEquiv, fig2FaceDeg, fig2CombLapWithFace_def] <;> norm_num
/-- Reindexing `edgeCombLapMatrix fig2Digraph ℝ` yields `fig2CombLapWithHole`. -/
theorem submatrix_edgeCombLapMatrix_fig2Digraph :
    (edgeCombLapMatrix fig2Digraph ℝ).submatrix fig2ArcEquiv fig2ArcEquiv =
      fig2CombLapWithHole := by
  ext i j; rw [Matrix.submatrix_apply, edgeCombLapMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [fig2ArcEquiv, fig2CombLapWithHole_def] <;> norm_num
/-- Nullity $4 - \mathrm{rank} = 0$ for `fig2CombLapWithFace`. -/
theorem four_sub_rank_fig2CombLapWithFace : 4 - fig2CombLapWithFace.rank = 0 := by
  have hdet : fig2CombLapWithFace.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, fig2CombLapWithFace_def, Matrix.submatrix, Fin.succAbove]; norm_num
  have hr : fig2CombLapWithFace.rank = 4 := by simpa using Matrix.rank_of_det_ne_zero hdet
  omega
/-- Nullity $4 - \mathrm{rank} = 1$ for `fig2CombLapWithHole`. -/
theorem four_sub_rank_fig2CombLapWithHole : 4 - fig2CombLapWithHole.rank = 1 := by
  rw [← submatrix_edgeCombLapMatrix_fig2Digraph, Matrix.rank_submatrix,
    rank_edgeCombLapMatrix fig2Digraph,
    rank_dirIncMatrix_eq_rank_lapMatrix isOrientationOf_fig2Digraph_fig1Graph,
    rank_lapMatrix_of_connected fig1Graph connected_fig1Graph, Fintype.card_fin]

/-- Connected four-vertex oriented diamond digraph on `Fin 4` with five directed arcs. -/
def diamondDigraph : Digraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3)
@[simp] theorem diamondDigraph_adj {i j : Fin 4} : diamondDigraph.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
  rfl
/-- Decidable adjacency instance for `diamondDigraph`. -/
instance instDecidableRelDiamondDigraphAdj : DecidableRel diamondDigraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨
    (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3)))
/-- Enumeration of the five directed arcs of `diamondDigraph`. -/
def diamondArcEquiv : Fin 5 ≃ diamondDigraph.arcSet where
  toFun | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(1, 2), by decide⟩ | 2 => ⟨(0, 2), by decide⟩
        | 3 => ⟨(0, 3), by decide⟩ | 4 => ⟨(2, 3), by decide⟩
  invFun e := if e.1 = (0, 1) then 0 else if e.1 = (1, 2) then 1 else if e.1 = (0, 2) then 2
    else if e.1 = (0, 3) then 3 else 4
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨⟨i, j⟩, he⟩ ↦ by revert i j he; decide
/-- Underlying four-vertex simple diamond graph on `Fin 4` with five edges and $\beta_1 = 2$. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj i j := diamondDigraph.Adj i j ∨ diamondDigraph.Adj j i
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨by decide⟩
@[simp] theorem diamondGraph_adj {i j : Fin 4} :
    diamondGraph.Adj i j ↔ diamondDigraph.Adj i j ∨ diamondDigraph.Adj j i := by rfl
/-- Decidable adjacency instance for `diamondGraph`. -/
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (diamondDigraph.Adj i j ∨ diamondDigraph.Adj j i))
/-- `diamondGraph` is connected. -/
theorem connected_diamondGraph : diamondGraph.Connected := by
  have h0 (v : Fin 4) : diamondGraph.Reachable 0 v := by
    fin_cases v; exacts [.refl 0, SimpleGraph.Adj.reachable (by decide),
      SimpleGraph.Adj.reachable (by decide), SimpleGraph.Adj.reachable (by decide)]
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
/-- `diamondDigraph` is an orientation of `diamondGraph`. -/
theorem isOrientationOf_diamondDigraph_diamondGraph :
    diamondDigraph.IsOrientationOf diamondGraph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  exact ⟨by ext i j; change (diamondDigraph.Adj i j ∧ diamondDigraph.Adj j i) ↔ False
            revert i j; decide, by ext i j; rfl⟩
/-- `diamondDigraph` has $5$ directed arcs. -/
theorem card_arcSet_diamondDigraph : Fintype.card diamondDigraph.arcSet = 5 := by
  simpa using Fintype.card_congr diamondArcEquiv.symm
/-- `diamondGraph` has cyclomatic number $\beta_1 = 2$. -/
theorem cyclomaticNumber_diamondGraph : diamondGraph.cyclomaticNumber = 2 := by
  have hedge : diamondGraph.edgeFinset.card = 5 := by decide
  rw [connected_diamondGraph.cyclomaticNumber_eq, hedge, Fintype.card_fin]

/-- Boundary matrix $B_2$ of the single filled triangle face $F = (0, 2, 3)$ on `diamondDigraph`. -/
def diamondFaceBoundary : Matrix diamondDigraph.arcSet (Fin 1) ℝ :=
  Matrix.of fun e _ ↦ if e.1 = (0, 2) ∨ e.1 = (2, 3) then 1 else if e.1 = (0, 3) then -1 else 0
@[simp] theorem diamondFaceBoundary_apply (e : diamondDigraph.arcSet) (i : Fin 1) :
    diamondFaceBoundary e i =
      if e.1 = (0, 2) ∨ e.1 = (2, 3) then 1 else if e.1 = (0, 3) then -1 else 0 := by rfl
/-- Face-degree function on `diamondDigraph` for the single filled triangle face $(0, 2, 3)$. -/
def diamondFaceDeg (e : diamondDigraph.arcSet) : ℕ :=
  if e.1 = (0, 2) ∨ e.1 = (2, 3) ∨ e.1 = (0, 3) then 1 else 0
@[simp] theorem diamondFaceDeg_apply (e : diamondDigraph.arcSet) :
    diamondFaceDeg e = if e.1 = (0, 2) ∨ e.1 = (2, 3) ∨ e.1 = (0, 3) then 1 else 0 := by rfl
/-- Chain-complex boundary identity $B_1 B_2 = 0$ on `diamondDigraph`. -/
theorem dirIncMatrix_mul_diamondFaceBoundary :
    dirIncMatrix diamondDigraph ℝ * diamondFaceBoundary = 0 := by
  ext v j; fin_cases j
  rw [Matrix.mul_apply, Matrix.zero_apply, ← diamondArcEquiv.sum_comp, Fin.sum_univ_five]
  fin_cases v <;> simp [diamondArcEquiv, dirIncMatrix_apply, diamondFaceBoundary_apply]
/-- The single-face boundary matrix `diamondFaceBoundary` has rank $1$. -/
theorem rank_diamondFaceBoundary : diamondFaceBoundary.rank = 1 := by
  apply le_antisymm (by simpa using Matrix.rank_le_card_width diamondFaceBoundary)
  change 1 ≤ Module.finrank ℝ (LinearMap.range (Matrix.toLin' diamondFaceBoundary))
  rw [Submodule.one_le_finrank_iff]; intro hbot
  have hmem : (diamondFaceBoundary *ᵥ fun _ ↦ 1) ∈
      LinearMap.range (Matrix.toLin' diamondFaceBoundary) := ⟨fun _ ↦ 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have he := congrFun hmem (diamondArcEquiv 2)
  simp [Matrix.mulVec, dotProduct, diamondArcEquiv] at he
/-- On `diamondDigraph` with one filled triangle face, the Hodge 1-Laplacian nullity equals the
true cellular first Betti number $5 - \mathrm{rank}(L_1^{\mathrm{Hodge}}) = 2 - 1 = 1$. -/
theorem five_sub_rank_hodgeCombLapMatrix_diamond :
    5 - (hodgeCombLapMatrix diamondDigraph diamondFaceBoundary).rank = 1 := by
  have h := (card_arcSet_sub_rank_hodgeCombLapMatrix
    isOrientationOf_diamondDigraph_diamondGraph dirIncMatrix_mul_diamondFaceBoundary).2
  rwa [card_arcSet_diamondDigraph, cyclomaticNumber_diamondGraph, rank_diamondFaceBoundary] at h
/-- On `diamondDigraph` with one filled triangle face, `faceCombLapMatrix` has full rank $5$,
giving $5 - \mathrm{rank}(L_1) = 0 \ne 1$. -/
theorem five_sub_rank_faceCombLapMatrix_diamond :
    5 - (faceCombLapMatrix diamondDigraph diamondFaceDeg ℝ).rank = 0 := by
  have hker : LinearMap.ker (Matrix.toLin'
      (faceCombLapMatrix diamondDigraph diamondFaceDeg ℝ)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hrow (i : Fin 5) : ∑ k : Fin 5,
        faceCombLapMatrix diamondDigraph diamondFaceDeg ℝ
          (diamondArcEquiv i) (diamondArcEquiv k) * (x ∘ diamondArcEquiv) k = 0 := by
      have hi := congrFun (LinearMap.mem_ker.mp hx) (diamondArcEquiv i)
      rwa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ← diamondArcEquiv.sum_comp] at hi
    generalize hy_def : x ∘ diamondArcEquiv = y at hrow
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3; have h4 := hrow 4
    simp only [Fin.sum_univ_five, faceCombLapMatrix_def, Matrix.add_apply,
      edgeCombLapMatrix_apply, Matrix.diagonal_apply, diamondArcEquiv, diamondFaceDeg_apply]
      at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    have hy0 : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    ext e; rw [← diamondArcEquiv.apply_symm_apply e]
    refine (congrFun hy_def (diamondArcEquiv.symm e)).trans ?_
    generalize diamondArcEquiv.symm e = k; fin_cases k <;> simp [Fin.reduceFinMk, hy0]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (faceCombLapMatrix diamondDigraph diamondFaceDeg ℝ))
  have hr : Module.finrank ℝ
      (LinearMap.range (Matrix.toLin' (faceCombLapMatrix diamondDigraph diamondFaceDeg ℝ))) =
      (faceCombLapMatrix diamondDigraph diamondFaceDeg ℝ).rank := rfl
  rw [Module.finrank_fintype_fun_eq_card, card_arcSet_diamondDigraph, hker, finrank_bot,
    add_zero, hr] at hrn; omega
/-- Discrepancy between `faceCombLapMatrix` and `hodgeCombLapMatrix` on `diamondDigraph`. -/
theorem diamond_faceCombLapMatrix_nullity_ne_hodgeCombLapMatrix :
    5 - (faceCombLapMatrix diamondDigraph diamondFaceDeg ℝ).rank ≠
      5 - (hodgeCombLapMatrix diamondDigraph diamondFaceBoundary).rank := by
  rw [five_sub_rank_faceCombLapMatrix_diamond, five_sub_rank_hodgeCombLapMatrix_diamond]; decide

end FourVertexExamplesAndCounterexample

/-! ### 5. Massless Free Lattice Scalar Boson Zero Modes -/

section LatticeBosonZeroModes

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Free lattice scalar action as $-\frac{1}{2}$ times the graph Laplacian quadratic form. -/
theorem latticeBosonAction_eq_neg_half_mul_lapMatrix (φ : V → ℝ) :
    latticeBosonAction G φ = -(1 / 2 : ℝ) * (φ ⬝ᵥ (G.lapMatrix ℝ *ᵥ φ)) := by
  rw [latticeBosonAction_apply, latticeBosonOp_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
/-- Expansion of the massless free lattice scalar action over adjacent vertex pairs. -/
theorem latticeBosonAction_eq_sum_sq_sub (φ : V → ℝ) :
    latticeBosonAction G φ =
      -(1 / 4 : ℝ) * ∑ i : V, ∑ j : V, if G.Adj i j then (φ i - φ j) ^ 2 else 0 := by
  have hquad : φ ⬝ᵥ (G.lapMatrix ℝ *ᵥ φ) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (φ i - φ j) ^ 2 else 0) / 2 := by
    simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ φ
  rw [latticeBosonAction_eq_neg_half_mul_lapMatrix G φ, hquad]; ring
/-- The zero-mode subspace of $\mathcal{B} = -\frac{1}{2} L(G)$ equals $\ker(L(G))$. -/
theorem ker_toLin'_latticeBosonOp :
    LinearMap.ker (Matrix.toLin' (latticeBosonOp G)) =
      LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ)) := by ext φ; simp [latticeBosonOp_def]
/-- Equality of zero-mode dimensions $\dim_{\mathbb{R}} \ker(\mathcal{B}) =
\dim_{\mathbb{R}} \ker(L(G))$. -/
theorem finrank_ker_toLin'_latticeBosonOp_eq_finrank_ker_lapMatrix :
    Module.finrank ℝ (Matrix.toLin' (latticeBosonOp G)).ker =
      Module.finrank ℝ (Matrix.toLin' (G.lapMatrix ℝ)).ker := by rw [ker_toLin'_latticeBosonOp G]
/-- The number of zero modes of $\mathcal{B}$ on a finite simple graph $G$ equals $\beta_0(G)$. -/
theorem finrank_ker_toLin'_latticeBosonOp :
    Module.finrank ℝ (Matrix.toLin' (latticeBosonOp G)).ker = bettiZero G := by
  rw [finrank_ker_toLin'_latticeBosonOp_eq_finrank_ker_lapMatrix G, finrank_ker_toLin'_lapMatrix G]
/-- On any connected finite simple graph $G$, $\dim_{\mathbb{R}} \ker(\mathcal{B}) = 1$. -/
theorem finrank_ker_toLin'_latticeBosonOp_of_connected (hG : G.Connected) :
    Module.finrank ℝ (Matrix.toLin' (latticeBosonOp G)).ker = 1 := by
  rw [finrank_ker_toLin'_latticeBosonOp G, bettiZero_eq_one_of_connected hG]

end LatticeBosonZeroModes

end Papers.arxiv_2311_11320

end
