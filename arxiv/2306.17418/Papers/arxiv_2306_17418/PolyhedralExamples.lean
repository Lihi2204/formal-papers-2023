module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17418.DualGraph

/-!
# Polyhedral Examples, Dual-Graph Counterexamples, and Appendix B 27-Region Bipartition

Explicit `ReluFFNN` witnesses, Discrepancy counterexamples 5 and 6 for multi-layer dual graphs,
and the Appendix B 27-region dictionary and bipartition (`arXiv:2306.17418v1`,
`arXiv.tex`, Figure 6 `poly_decomp_with_dicts.png`).

- **Generic 3-line witness** (Sec. 2.3): `genericThreeLineNet`, `genericThreeLineNet_width`,
  `exists_generic_three_line_reluFFNN_one`.
- **Discrepancy 5 & 6** (Sec. 2.3, `arXiv.tex` lines 264, 300, 311, 316–318):
  `exists_oddCycle_dualGraph_reluFFNN` (5-cone `L = 2` non-bipartite dual graph with 5-cycle and
  Hamming-2 facet adjacency), `exists_hammingDist_eq_one_disjoint_polyhedra` (`L = 2` on `ℝ¹`
  under `NoCodimOneDoubleZero` with disjoint Hamming-1 cells).
- **Appendix B** (`\label{appendix:2Dpoly}`, `arXiv.tex` lines 597–612): `appendix2DBitVec`,
  `injective_appendix2DBitVec`, `hammingDist_appendix2D_22_23`, `appendix2DDualGraph`,
  `appendix2DV1`, `appendix2DV2`, `isBipartiteWith_appendix2D`, `isBipartite_appendix2DDualGraph`,
  `appendix2D_figure6_edges_mem_dualGraph`.
-/

public section

noncomputable section
open Set Filter Topology Matrix
open scoped BigOperators

namespace Papers.arxiv_2306_17418

/-! ### 1. Geometric, Summation, and Graph Helpers -/

private lemma fin1_dotProduct {n : ℕ} (hn : n = 1) (u v : Fin n → ℝ) :
    u ⬝ᵥ v = u ⟨0, hn ▸ Nat.zero_lt_one⟩ * v ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
  subst hn; rw [dotProduct, Fin.sum_univ_one]; rfl

private lemma fin2_dotProduct {n : ℕ} (hn : n = 2) (u v : Fin n → ℝ) :
    u ⬝ᵥ v = u ⟨0, hn ▸ Nat.zero_lt_two⟩ * v ⟨0, hn ▸ Nat.zero_lt_two⟩ +
      u ⟨1, hn ▸ Nat.one_lt_two⟩ * v ⟨1, hn ▸ Nat.one_lt_two⟩ := by
  subst hn; rw [dotProduct, Fin.sum_univ_two]; rfl

private lemma fin2_diag_mul {o m n : ℕ} (hm : m = 2) (A : Matrix (Fin o) (Fin m) ℝ)
    (d : Fin m → ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (k : Fin o) (r : Fin n) :
    (A * Matrix.diagonal d * B) k r =
      A k ⟨0, hm ▸ Nat.zero_lt_two⟩ * d ⟨0, hm ▸ Nat.zero_lt_two⟩ *
        B ⟨0, hm ▸ Nat.zero_lt_two⟩ r +
      A k ⟨1, hm ▸ Nat.one_lt_two⟩ * d ⟨1, hm ▸ Nat.one_lt_two⟩ *
        B ⟨1, hm ▸ Nat.one_lt_two⟩ r := by
  subst hm; simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

private lemma fin2_diag_mulVec {o m : ℕ} (hm : m = 2) (A : Matrix (Fin o) (Fin m) ℝ)
    (d v : Fin m → ℝ) (k : Fin o) :
    (A *ᵥ (Matrix.diagonal d *ᵥ v)) k =
      A k ⟨0, hm ▸ Nat.zero_lt_two⟩ *
        (d ⟨0, hm ▸ Nat.zero_lt_two⟩ * v ⟨0, hm ▸ Nat.zero_lt_two⟩) +
      A k ⟨1, hm ▸ Nat.one_lt_two⟩ *
        (d ⟨1, hm ▸ Nat.one_lt_two⟩ * v ⟨1, hm ▸ Nat.one_lt_two⟩) := by
  subst hm; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two]

private def linDual2 {d : ℕ} (r0 r1 : Fin d) (a b : ℝ) : StrongDual ℝ (Fin d → ℝ) :=
  a • ContinuousLinearMap.proj r0 + b • ContinuousLinearMap.proj r1

private lemma linDual2_apply {d : ℕ} (r0 r1 : Fin d) (a b : ℝ) (x : Fin d → ℝ) :
    linDual2 r0 r1 a b x = a * x r0 + b * x r1 := by simp [linDual2]

private lemma linDual2_ne_zero {d : ℕ} {r0 r1 : Fin d} (hne : r0 ≠ r1) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) : linDual2 r0 r1 a b ≠ 0 := by
  intro h0; rcases h with ha | hb
  · have h1 := DFunLike.congr_fun h0 (fun k ↦ if k = r0 then (1 : ℝ) else 0)
    rw [linDual2_apply, zero_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne] at h1; exact ha (by linarith)
  · have h1 := DFunLike.congr_fun h0 (fun k ↦ if k = r1 then (1 : ℝ) else 0)
    rw [linDual2_apply, zero_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1; exact hb (by linarith)

private lemma isFacet_halfspace_fin2 {d : ℕ} (hd : d = 2) {P F : Set (Fin d → ℝ)}
    (hint : (interior P).Nonempty) (f : StrongDual ℝ (Fin d → ℝ)) (c : ℝ) (hf_ne : f ≠ 0)
    (hP_le : ∀ x ∈ P, f x ≤ c) (hF_eq : F = {x ∈ P | f x = c})
    {p q : Fin d → ℝ} (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q)
    {z : Fin d → ℝ} (hz : z ∈ P) (hz_lt : f z < c) : Convex.IsFacet P F := by
  subst hd
  have hface : Convex.IsFace P F := by
    rw [Convex.isFace_iff]; intro _; refine ⟨f, ?_⟩; rw [hF_eq]; ext x
    simp only [mem_ofPred_eq]; refine and_congr_right fun hxP ↦
      ⟨fun heq y hy ↦ heq ▸ hP_le y hy, fun hmax ↦ le_antisymm (hP_le x hxP) ?_⟩
    have hp_eq : f p = c := (hF_eq ▸ hp).2; linarith [hmax p (hF_eq ▸ hp).1]
  have hdim_P : Convex.affineDim P = 2 := affineDim_eq_of_interior_nonempty hint
  have hvec : vectorSpan ℝ F ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    have hfx : f x = c := (hF_eq ▸ hx).2; have hfy : f y = c := (hF_eq ▸ hy).2
    change f (x - y) = 0; rw [map_sub, hfx, hfy, sub_self]
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f.toLinearMap) fun h0 ↦ hf_ne
    (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)
  rw [Module.finrank_pi, Fintype.card_fin] at hker
  have hdim_F_le : Convex.affineDim F ≤ 1 := by
    rw [Convex.affineDim_def]; have := Submodule.finrank_mono hvec; omega
  have hdim_F_pos : 0 < Convex.affineDim F := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero, Convex.affineDim_def, Submodule.finrank_eq_zero] at h0
    exact hpq (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (h0 ▸ vsub_mem_vectorSpan ℝ hp hq)))
  exact Convex.isFacet_iff.mpr ⟨hface, ⟨p, hp⟩, fun heq ↦ hz_lt.ne (hF_eq ▸ (heq.symm ▸ hz)).2,
    by rw [hdim_P]; omega⟩

private lemma sharesFacet_fin2_of_sep {d : ℕ} (hd : d = 2) {P₁ P₂ : Set (Fin d → ℝ)}
    (hint₁ : (interior P₁).Nonempty) (hint₂ : (interior P₂).Nonempty)
    (f : StrongDual ℝ (Fin d → ℝ)) (hf_ne : f ≠ 0)
    (h1 : ∀ x ∈ P₁, f x ≤ 0) (h2 : ∀ x ∈ P₂, 0 ≤ f x)
    (heq : {x ∈ P₁ | f x = 0} = {x ∈ P₂ | f x = 0})
    {p q : Fin d → ℝ} (hp : p ∈ {x ∈ P₁ | f x = 0}) (hq : q ∈ {x ∈ P₁ | f x = 0}) (hpq : p ≠ q)
    {z₁ z₂ : Fin d → ℝ} (hz₁ : z₁ ∈ P₁) (hz₁_lt : f z₁ < 0)
    (hz₂ : z₂ ∈ P₂) (hz₂_gt : 0 < f z₂) :
    P₁ ≠ P₂ ∧ ∃ F, Convex.IsFacet P₁ F ∧ Convex.IsFacet P₂ F := by
  refine ⟨fun hP ↦ by linarith [h2 z₁ (hP ▸ hz₁)], {x ∈ P₁ | f x = 0},
    isFacet_halfspace_fin2 hd hint₁ f 0 hf_ne h1 rfl hp hq hpq hz₁ hz₁_lt,
    isFacet_halfspace_fin2 hd hint₂ (-f) 0 (neg_ne_zero.mpr hf_ne)
      (fun x hx ↦ neg_nonpos.mpr (h2 x hx)) ?_ hp hq hpq hz₂ (neg_lt_zero.mpr hz₂_gt)⟩
  rw [heq]; ext x; simp only [mem_ofPred_eq, neg_apply, neg_eq_zero]

private lemma affineDim_eq_zero_of_all_eq {d : ℕ} {S : Set (Fin d → ℝ)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x = y) : Convex.affineDim S = 0 := by
  rw [Convex.affineDim_def, Submodule.finrank_eq_zero, eq_bot_iff, vectorSpan_def,
    Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩; simp [h x hx y hy]

private lemma not_isBipartite_of_fiveCycle {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) : ¬ G.IsBipartite := by
  intro hbip; obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  rcases hst.mem_of_adj h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact (Set.disjoint_left.mp hst.disjoint) h0 (hst.mem_of_mem_adj (hst.symm.mem_of_mem_adj
      (hst.mem_of_mem_adj (hst.symm.mem_of_mem_adj h1 h12) h23) h34) h40)
  · exact (Set.disjoint_left.mp hst.disjoint) (hst.symm.mem_of_mem_adj (hst.mem_of_mem_adj
      (hst.symm.mem_of_mem_adj (hst.mem_of_mem_adj h1 h12) h23) h34) h40) h0

private def mkPt2 {d : ℕ} (a b : ℝ) (k : Fin d) : ℝ := if k.1 = 0 then a else b
private lemma mkPt2_zero {d : ℕ} (a b : ℝ) (r0 : Fin d) (h0 : r0.1 = 0) : mkPt2 a b r0 = a := by
  simp [mkPt2, h0]
private lemma mkPt2_one {d : ℕ} (a b : ℝ) (r1 : Fin d) (h1 : r1.1 ≠ 0) : mkPt2 a b r1 = b := by
  simp [mkPt2, h1]

/-! ### 2. Joint Non-Vacuity & Generic 3-Line 1-Hidden-Layer Witness -/

/-- Generic 1-hidden-layer ReLU network on `ℝ²` (`width = ![2, 3, 1]`) whose three hidden lines
`x₀ = 0`, `x₁ = 0`, and `x₀ + x₁ - 1 = 0` are in general position, cutting `ℝ²` into `7 < 2³`
full-dimensional cells (both bounded and unbounded). -/
def genericThreeLineNet : ReluFFNN 1 where
  width := ![2, 3, 1]
  params := fun
    | ⟨0, _⟩ => (!![1, 0; 0, 1; 1, 1], ![0, 0, -1]) | ⟨1, _⟩ => (!![1, 1, 1], 0)

@[simp] lemma genericThreeLineNet_width : genericThreeLineNet.width = ![2, 3, 1] := by rfl

private lemma genericThreeLineNet_pre0 (x : Fin genericThreeLineNet.inputDim → ℝ) :
    genericThreeLineNet.preActivation 0 x ⟨0, by decide⟩ = x ⟨0, by decide⟩ ∧
    genericThreeLineNet.preActivation 0 x ⟨1, by decide⟩ = x ⟨1, by decide⟩ ∧
    genericThreeLineNet.preActivation 0 x ⟨2, by decide⟩ =
      x ⟨0, by decide⟩ + x ⟨1, by decide⟩ - 1 := by
  have hi : genericThreeLineNet.inputDim = 2 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [ReluFFNN.preActivation_zero_apply, fin2_dotProduct hi]
  · change 1 * x ⟨0, by decide⟩ + 0 * x ⟨1, by decide⟩ + 0 = x ⟨0, by decide⟩; ring
  · change 0 * x ⟨0, by decide⟩ + 1 * x ⟨1, by decide⟩ + 0 = x ⟨1, by decide⟩; ring
  · change 1 * x ⟨0, by decide⟩ + 1 * x ⟨1, by decide⟩ + (-1) = _; ring

/-- Joint non-vacuity and generic 3-line witness for 1-hidden-layer ReLU networks on `ℝ²`:
`genericThreeLineNet` has nonzero hidden weights, satisfies `NoCodimOneDoubleZero`, realizes
`7 < 2 ^ 3` binary patterns (with `(false, false, true)` giving the empty polyhedron), admits both
bounded and unbounded full-dimensional cells, and has a connected bipartite dual graph whose
geodesic distance equals Hamming distance. -/
theorem exists_generic_three_line_reluFFNN_one :
    ∃ N : ReluFFNN 1,
      (∀ j, N.hiddenWeight 0 j ≠ 0) ∧
      N.NoCodimOneDoubleZero ∧
      (Set.range N.bitVec).ncard = 7 ∧
      (Set.range N.bitVec).ncard < 2 ^ N.totalHiddenNodes ∧
      (∃ s : N.HiddenNode → Bool, N.polyhedron s = ∅) ∧
      (∃ C : N.FullDimCell, Bornology.IsBounded C.1) ∧
      (∃ C : N.FullDimCell, ¬ Bornology.IsBounded C.1) ∧
      N.dualGraph.Connected ∧
      N.dualGraph.IsBipartite ∧
      ∀ C₁ C₂ : N.FullDimCell,
        N.dualGraph.dist C₁ C₂ = hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) := by
  let N := genericThreeLineNet
  let r0 : Fin N.inputDim := ⟨0, by decide⟩; let r1 : Fin N.inputDim := ⟨1, by decide⟩
  let j0 : Fin (N.hiddenWidth 0) := ⟨0, by decide⟩
  let j1 : Fin (N.hiddenWidth 0) := ⟨1, by decide⟩
  let j2 : Fin (N.hiddenWidth 0) := ⟨2, by decide⟩
  have hpre : ∀ x : Fin N.inputDim → ℝ,
      N.preActivation 0 x j0 = x r0 ∧ N.preActivation 0 x j1 = x r1 ∧
      N.preActivation 0 x j2 = x r0 + x r1 - 1 := genericThreeLineNet_pre0
  have hw : ∀ j, N.hiddenWeight 0 j ≠ 0 := fun j h0 ↦ by
    fin_cases j <;> [have h := congrFun h0 r0; have h := congrFun h0 r1;
      have h := congrFun h0 r0] <;> change (1 : ℝ) = 0 at h <;> norm_num at h
  have hgp : N.NoCodimOneDoubleZero := by
    intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hne S _ hboth
    obtain rfl := Subsingleton.elim i₁ 0; obtain rfl := Subsingleton.elim i₂ 0
    have hjne : a₁ ≠ a₂ := fun hj ↦ hne (by subst hj; rfl)
    suffices Convex.affineDim S = 0 by change Convex.affineDim S + 1 < 2; omega
    apply affineDim_eq_zero_of_all_eq; intro x hx y hy
    obtain ⟨hx0, hx1', hx2'⟩ := hpre x; obtain ⟨hy0, hy1', hy2'⟩ := hpre y
    have ⟨hx1, hx2⟩ := hboth x hx; have ⟨hy1, hy2⟩ := hboth y hy
    fin_cases a₁ <;> fin_cases a₂ <;>
      first | exact absurd rfl hjne | (ext k; fin_cases k <;> linarith)
  let sEmpty : N.HiddenNode → Bool := fun p ↦ decide (p.2.1 = 2)
  have hsEmpty_eq : N.polyhedron sEmpty = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro x hx
    have hx' := (N.mem_polyhedron_layerOne_iff sEmpty x).mp hx
    have h0 := hx' j0; have h1 := hx' j1; have h2 := hx' j2; obtain ⟨p0, p1, p2⟩ := hpre x
    rw [show sEmpty ⟨0, j0⟩ = false by decide, signOfBit_false, one_mul, p0] at h0
    rw [show sEmpty ⟨0, j1⟩ = false by decide, signOfBit_false, one_mul, p1] at h1
    rw [show sEmpty ⟨0, j2⟩ = true by decide, signOfBit_true, neg_mul, one_mul, p2] at h2
    linarith
  have hmk0 (a b : ℝ) : mkPt2 a b r0 = a := mkPt2_zero a b r0 rfl
  have hmk1 (a b : ℝ) : mkPt2 a b r1 = b := mkPt2_one a b r1 (by decide)
  have hrange_eq : Set.range N.bitVec = ({sEmpty}ᶜ : Set (N.HiddenNode → Bool)) := by
    ext s; refine ⟨fun ⟨x, hx⟩ hmem ↦ ?_, fun hmem ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hmem
      exact (Set.eq_empty_iff_forall_notMem.mp hsEmpty_eq x)
        (N.mem_polyhedron_of_bitVec_eq (hx.trans hmem))
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hmem
      have mkPt (a b : ℝ) (h0 : decide (0 < a) = s ⟨0, j0⟩)
          (h1 : decide (0 < b) = s ⟨0, j1⟩) (h2 : decide (0 < a + b - 1) = s ⟨0, j2⟩) :
          s ∈ Set.range N.bitVec := by
        refine ⟨mkPt2 a b, ?_⟩; ext ⟨i, j⟩; obtain rfl := Subsingleton.elim i 0
        obtain ⟨p0, p1, p2⟩ := hpre (mkPt2 a b); fin_cases j <;> rw [ReluFFNN.bitVec_apply]
        · rw [p0, hmk0, h0]
        · rw [p1, hmk1, h1]
        · rw [p2, hmk0, hmk1, h2]
      cases hb0 : s ⟨0, j0⟩ <;> cases hb1 : s ⟨0, j1⟩ <;> cases hb2 : s ⟨0, j2⟩
      · exact mkPt (-1) (-1) (by norm_num [hb0]) (by norm_num [hb1]) (by norm_num [hb2])
      · refine False.elim (hmem ?_); ext ⟨i, j⟩; obtain rfl := Subsingleton.elim i 0
        fin_cases j <;> [exact hb0.trans (by decide); exact hb1.trans (by decide);
          exact hb2.trans (by decide)]
      · exact mkPt (-1) 1 (by norm_num [hb0]) (by norm_num [hb1]) (by norm_num [hb2])
      · exact mkPt (-1) 3 (by norm_num [hb0]) (by norm_num [hb1]) (by norm_num [hb2])
      · exact mkPt 1 (-1) (by norm_num [hb0]) (by norm_num [hb1]) (by norm_num [hb2])
      · exact mkPt 3 (-1) (by norm_num [hb0]) (by norm_num [hb1]) (by norm_num [hb2])
      · exact mkPt (1 / 4) (1 / 4) (by norm_num [hb0]) (by norm_num [hb1]) (by norm_num [hb2])
      · exact mkPt 1 1 (by norm_num [hb0]) (by norm_num [hb1]) (by norm_num [hb2])
  have htot : N.totalHiddenNodes = 3 := by rw [ReluFFNN.totalHiddenNodes_def]; decide
  have hncard : (Set.range N.bitVec).ncard = 7 := by
    rw [hrange_eq, Set.compl_eq_univ_sdiff, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
      Nat.card_eq_fintype_card, N.card_bitPattern, htot, Set.ncard_singleton]; norm_num
  let sBdd : N.HiddenNode → Bool := fun p ↦ decide (p.2.1 ≠ 2)
  have hBdd_int : mkPt2 (1 / 4) (1 / 4) ∈ interior (N.polyhedron sBdd) := by
    rw [N.mem_interior_polyhedron_layerOne_iff hw sBdd]
    obtain ⟨p0, p1, p2⟩ := hpre (mkPt2 (1 / 4) (1 / 4)); intro j; fin_cases j <;>
      [rw [p0, hmk0, show sBdd ⟨0, j0⟩ = true by decide, signOfBit_true];
       rw [p1, hmk1, show sBdd ⟨0, j1⟩ = true by decide, signOfBit_true];
       rw [p2, hmk0, hmk1, show sBdd ⟨0, j2⟩ = false by decide, signOfBit_false]] <;> norm_num
  let C_bdd : N.FullDimCell := ⟨N.polyhedron sBdd, ⟨sBdd, rfl⟩, ⟨_, hBdd_int⟩⟩
  have h_isBdd : Bornology.IsBounded C_bdd.1 := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun x hx ↦ ?_
    have hx' := (N.mem_polyhedron_layerOne_iff sBdd x).mp hx
    have h0 := hx' j0; have h1 := hx' j1; have h2 := hx' j2; obtain ⟨p0, p1, p2⟩ := hpre x
    rw [show sBdd ⟨0, j0⟩ = true by decide, signOfBit_true, neg_mul, one_mul, p0] at h0
    rw [show sBdd ⟨0, j1⟩ = true by decide, signOfBit_true, neg_mul, one_mul, p1] at h1
    rw [show sBdd ⟨0, j2⟩ = false by decide, signOfBit_false, one_mul, p2] at h2
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]; intro k
    fin_cases k <;> rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le] <;>
      constructor <;> linarith
  let sUnbdd : N.HiddenNode → Bool := fun _ ↦ false
  have hUnbdd_int : mkPt2 (-1) (-1) ∈ interior (N.polyhedron sUnbdd) := by
    rw [N.mem_interior_polyhedron_layerOne_iff hw sUnbdd]
    obtain ⟨p0, p1, p2⟩ := hpre (mkPt2 (-1) (-1)); intro j; fin_cases j <;>
      [rw [p0, hmk0]; rw [p1, hmk1]; rw [p2, hmk0, hmk1]] <;> simp [sUnbdd]; norm_num
  let C_unbdd : N.FullDimCell := ⟨N.polyhedron sUnbdd, ⟨sUnbdd, rfl⟩, ⟨_, hUnbdd_int⟩⟩
  have h_notBdd : ¬ Bornology.IsBounded C_unbdd.1 := by
    intro hb; obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : Fin N.inputDim → ℝ)
    let z : Fin N.inputDim → ℝ := fun _ ↦ -(max r 0 + 1)
    have hz_mem : z ∈ C_unbdd.1 := by
      change z ∈ N.polyhedron sUnbdd; rw [N.mem_polyhedron_layerOne_iff sUnbdd z]
      obtain ⟨p0, p1, p2⟩ := hpre z; intro j; fin_cases j <;> [rw [p0]; rw [p1]; rw [p2]] <;>
        simp only [sUnbdd, signOfBit_false, one_mul] <;> linarith [le_max_right r 0]
    have hd := (dist_le_pi_dist z 0 r0).trans (Metric.mem_closedBall.mp (hr hz_mem))
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, show z r0 = -(max r 0 + 1) from rfl,
      abs_neg, abs_of_pos (by linarith [le_max_right r 0])] at hd; linarith [le_max_left r 0]
  refine ⟨N, hw, hgp, hncard, by rw [hncard, htot]; norm_num, ⟨sEmpty, hsEmpty_eq⟩,
    ⟨C_bdd, h_isBdd⟩, ⟨C_unbdd, h_notBdd⟩, N.connected_dualGraph hgp,
    N.isBipartite_dualGraph hgp, N.dist_dualGraph_eq_hammingDist_layer_one hw hgp⟩

/-! ### 3. Discrepancy Counterexample 5: 5-Cone Odd Cycle (`L = 2`) -/

/-- **Discrepancy counterexample 5 (5-cone odd cycle & non-bipartite dual graph for `L = 2`)**:
The 2-hidden-layer 5-cone ReLU network on `ℝ²` (`W₁ = I₂, b₁ = 0, W₂ = [[1, -1]], b₂ = 0`) has
all hidden weight rows nonzero, yet:
1. Two full-dimensional cones `C₃ = {(x₀, x₁) | x₀ ≤ 0 ∧ x₁ ≤ 0}` and `C₄ = {(x₀, x₁) | 0 ≤ x₀ ∧
   x₁ ≤ 0}` share the 1D facet `{0} × (-∞, 0]` while differing in `2` bits (`hammingDist = 2`,
   `N.dualGraph.dist C₃ C₄ = 1`);
2. The `5` cones form a `5`-cycle in `N.dualGraph`, hence `¬ N.dualGraph.IsBipartite` and
   `¬ N.codimOneDualGraph.IsBipartite`. -/
theorem exists_oddCycle_dualGraph_reluFFNN :
    ∃ (N : ReluFFNN 2) (C₁ C₂ : N.FullDimCell),
      (∀ i j, N.hiddenWeight i j ≠ 0) ∧
      N.SharesFacet C₁.1 C₂.1 ∧
      hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 2 ∧
      N.dualGraph.dist C₁ C₂ = 1 ∧
      ¬ N.dualGraph.IsBipartite ∧
      ¬ N.codimOneDualGraph.IsBipartite := by
  let N : ReluFFNN 2 :=
    { width := ![2, 2, 1, 1], params := fun
        | ⟨0, _⟩ => ((1 : Matrix (Fin 2) (Fin 2) ℝ), 0)
        | ⟨1, _⟩ => ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ), 0)
        | ⟨2, _⟩ => ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) }
  let r0 : Fin N.inputDim := ⟨0, by decide⟩; let r1 : Fin N.inputDim := ⟨1, by decide⟩
  let j0 : Fin (N.hiddenWidth 0) := ⟨0, by decide⟩
  let j1 : Fin (N.hiddenWidth 0) := ⟨1, by decide⟩
  let k0 : Fin (N.hiddenWidth (0 : Fin 1).succ) := ⟨0, by decide⟩
  let n0 : N.HiddenNode := ⟨0, j0⟩; let n1 : N.HiddenNode := ⟨0, j1⟩
  let n2 : N.HiddenNode := ⟨(0 : Fin 1).succ, k0⟩
  have hr_ne : r0 ≠ r1 := by decide
  have hi2 : N.inputDim = 2 := rfl; have hhw : N.hiddenWidth 0 = 2 := rfl
  have hw : ∀ i j, N.hiddenWeight i j ≠ 0 := fun i j h0 ↦ by
    fin_cases i <;> [fin_cases j <;> [have h := congrFun h0 r0; have h := congrFun h0 r1];
      (fin_cases j; have h := congrFun h0 j0)] <;> change (1 : ℝ) = 0 at h <;> norm_num at h
  have hpre0 (z : Fin N.inputDim → ℝ) (j : Fin (N.hiddenWidth 0)) :
      N.preActivation 0 z j = z ⟨j.1, j.2⟩ := by
    rw [ReluFFNN.preActivation_zero_apply, fin2_dotProduct hi2]; fin_cases j <;> dsimp only
    · change 1 * z r0 + 0 * z r1 + 0 = z r0; ring
    · change 0 * z r0 + 1 * z r1 + 0 = z r1; ring
  let bv : Bool → Bool → Bool → N.HiddenNode → Bool := fun b0 b1 b2 p ↦ match p with
    | ⟨0, j⟩ => if j = j0 then b0 else b1 | ⟨1, _⟩ => b2
  have hpoly_bv (b0 b1 b2 : Bool) (x : Fin N.inputDim → ℝ) : x ∈ N.polyhedron (bv b0 b1 b2) ↔
      signOfBit b0 * x r0 ≤ 0 ∧ signOfBit b1 * x r1 ≤ 0 ∧
      signOfBit b2 * (bitToReal b0 * x r0 - bitToReal b1 * x r1) ≤ 0 := by
    rw [ReluFFNN.mem_polyhedron_iff]
    have hw0 : N.effectiveHiddenWeight (bv b0 b1 b2) (0 : Fin 1).castSucc = N.hiddenWeight 0 :=
      N.effectiveHiddenWeight_zero _
    have hb0 : N.effectiveHiddenBias (bv b0 b1 b2) (0 : Fin 1).castSucc = N.hiddenBias 0 :=
      N.effectiveHiddenBias_zero _
    have hW1 (r : Fin N.inputDim) : N.effectiveHiddenWeight (bv b0 b1 b2) (0 : Fin 1).succ k0 r =
        if r = r0 then bitToReal b0 else -bitToReal b1 := by
      rw [ReluFFNN.effectiveHiddenWeight_succ (L' := 1) N (bv b0 b1 b2) 0, hw0,
        fin2_diag_mul hhw (r := r)]
      fin_cases r <;> dsimp only
      · change 1 * bitToReal (bv b0 b1 b2 n0) * 1 + (-1) * bitToReal (bv b0 b1 b2 n1) * 0 = _
        rw [show bv b0 b1 b2 n0 = b0 by simp [bv, n0],
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
      · change 1 * bitToReal (bv b0 b1 b2 n0) * 0 + (-1) * bitToReal (bv b0 b1 b2 n1) * 1 = _
        rw [show bv b0 b1 b2 n1 = b1 by simp [bv, n1, j0, j1],
          ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne.symm]; ring
    have hb1 : N.effectiveHiddenBias (bv b0 b1 b2) (0 : Fin 1).succ k0 = 0 := by
      rw [ReluFFNN.effectiveHiddenBias_succ (L' := 1) N (bv b0 b1 b2) 0, hb0, Pi.add_apply,
        fin2_diag_mulVec hhw]
      change 1 * (bitToReal (bv b0 b1 b2 n0) * 0) +
        (-1) * (bitToReal (bv b0 b1 b2 n1) * 0) + 0 = 0; ring
    have hc (j : Fin (N.hiddenWidth 0)) (b : Bool) (r : Fin N.inputDim)
        (hs : bv b0 b1 b2 ⟨0, j⟩ = b) (hp : N.preActivation 0 x j = x r) :
        (N.constraintRow (bv b0 b1 b2) ⟨0, j⟩ ⬝ᵥ x ≤
          N.constraintRHS (bv b0 b1 b2) ⟨0, j⟩) ↔ signOfBit b * x r ≤ 0 := by
      rw [ReluFFNN.constraintRow_dotProduct_le_iff, ReluFFNN.effectiveHiddenWeight_zero,
        ReluFFNN.effectiveHiddenBias_zero, ← N.preActivation_zero_apply x j, hp, hs]
    have hc2 : (N.constraintRow (bv b0 b1 b2) n2 ⬝ᵥ x ≤ N.constraintRHS (bv b0 b1 b2) n2) ↔
        signOfBit b2 * (bitToReal b0 * x r0 - bitToReal b1 * x r1) ≤ 0 := by
      rw [show n2 = ⟨(0 : Fin 1).succ, k0⟩ from rfl, ReluFFNN.constraintRow_dotProduct_le_iff,
        show N.effectiveHiddenWeight (bv b0 b1 b2) (0 : Fin 1).succ k0 ⬝ᵥ x +
          N.effectiveHiddenBias (bv b0 b1 b2) (0 : Fin 1).succ k0 =
          bitToReal b0 * x r0 - bitToReal b1 * x r1 from by
          rw [hb1, add_zero, fin2_dotProduct hi2, hW1 r0, hW1 r1]
          simp only [↓reduceIte, hr_ne.symm]; ring]; rfl
    have h1 := hc j1 b1 r1 (by simp [bv, show j1 ≠ j0 by decide]) (hpre0 x j1)
    have h0 := hc j0 b0 r0 (by simp [bv, j0]) (hpre0 x j0)
    refine ⟨fun h ↦ ⟨h0.mp (h n0), h1.mp (h n1), hc2.mp (h n2)⟩, fun ⟨a0, a1, a2⟩ ⟨i, j⟩ ↦ ?_⟩
    fin_cases i; · fin_cases j <;> [exact h0.mpr a0; exact h1.mpr a1]
    · fin_cases j; exact hc2.mpr a2
  have hmk0 (a b : ℝ) : mkPt2 a b r0 = a := mkPt2_zero a b r0 rfl
  have hmk1 (a b : ℝ) : mkPt2 a b r1 = b := mkPt2_one a b r1 (by decide)
  have mkCell (b0 b1 b2 : Bool) (x : Fin N.inputDim → ℝ)
      (h : signOfBit b0 * x r0 < 0 ∧ signOfBit b1 * x r1 < 0 ∧ (b0 = false ∧ b1 = false ∨
        signOfBit b2 * (bitToReal b0 * x r0 - bitToReal b1 * x r1) < 0)) :
      N.IsFullDimPolyhedron (N.polyhedron (bv b0 b1 b2)) := by
    refine ⟨⟨bv b0 b1 b2, rfl⟩, ⟨x, ?_⟩⟩
    rcases h with ⟨hx0, hx1, ⟨rfl, rfl⟩ | hx2⟩
    · exact interior_maximal (show {z : Fin N.inputDim → ℝ | z r0 < 0 ∧ z r1 < 0} ⊆ _ from
          fun z hz ↦ (hpoly_bv false false b2 z).mpr ⟨by simpa using hz.1.le,
            by simpa using hz.2.le, by simp⟩) ((isOpen_lt (continuous_apply r0)
          continuous_const).inter (isOpen_lt (continuous_apply r1) continuous_const))
        ⟨by simpa using hx0, by simpa using hx1⟩
    · exact interior_maximal (show {z : Fin N.inputDim → ℝ | signOfBit b0 * z r0 < 0 ∧
          signOfBit b1 * z r1 < 0 ∧ signOfBit b2 * (bitToReal b0 * z r0 -
          bitToReal b1 * z r1) < 0} ⊆ _ from fun z hz ↦ (hpoly_bv b0 b1 b2 z).mpr ⟨hz.1.le,
            hz.2.1.le, hz.2.2.le⟩) ((isOpen_lt (continuous_const.mul (continuous_apply r0))
          continuous_const).inter ((isOpen_lt (continuous_const.mul (continuous_apply r1))
          continuous_const).inter (isOpen_lt (continuous_const.mul ((continuous_const.mul
          (continuous_apply r0)).sub (continuous_const.mul (continuous_apply r1))))
          continuous_const))) ⟨hx0, hx1, hx2⟩
  let x1a : Fin N.inputDim → ℝ := mkPt2 2 1; let x1b : Fin N.inputDim → ℝ := mkPt2 1 2
  let x2 : Fin N.inputDim → ℝ := mkPt2 (-1) 1
  let x3 : Fin N.inputDim → ℝ := mkPt2 (-1) (-1); let x4 : Fin N.inputDim → ℝ := mkPt2 1 (-1)
  let C1a : N.FullDimCell := ⟨_, mkCell true true true x1a (by simp [x1a, hmk0, hmk1])⟩
  let C1b : N.FullDimCell := ⟨_, mkCell true true false x1b (by simp [x1b, hmk0, hmk1])⟩
  let C2 : N.FullDimCell := ⟨_, mkCell false true false x2 (by simp [x2, hmk0, hmk1])⟩
  let C3 : N.FullDimCell := ⟨_, mkCell false false false x3 (by simp [x3, hmk0, hmk1])⟩
  let C4 : N.FullDimCell := ⟨_, mkCell true false true x4 (by simp [x4, hmk0, hmk1])⟩
  have hC1a (x : Fin N.inputDim → ℝ) : x ∈ C1a.1 ↔ 0 ≤ x r0 ∧ 0 ≤ x r1 ∧ x r1 ≤ x r0 := by
    change x ∈ N.polyhedron (bv true true true) ↔ _; rw [hpoly_bv]; simp
  have hC1b (x : Fin N.inputDim → ℝ) : x ∈ C1b.1 ↔ 0 ≤ x r0 ∧ 0 ≤ x r1 ∧ x r0 ≤ x r1 := by
    change x ∈ N.polyhedron (bv true true false) ↔ _; rw [hpoly_bv]; simp
  have hC2 (x : Fin N.inputDim → ℝ) : x ∈ C2.1 ↔ x r0 ≤ 0 ∧ 0 ≤ x r1 := by
    change x ∈ N.polyhedron (bv false true false) ↔ _; rw [hpoly_bv]; simp
  have hC3 (x : Fin N.inputDim → ℝ) : x ∈ C3.1 ↔ x r0 ≤ 0 ∧ x r1 ≤ 0 := by
    change x ∈ N.polyhedron (bv false false false) ↔ _; rw [hpoly_bv]; simp
  have hC4 (x : Fin N.inputDim → ℝ) : x ∈ C4.1 ↔ 0 ≤ x r0 ∧ x r1 ≤ 0 := by
    change x ∈ N.polyhedron (bv true false true) ↔ _
    rw [hpoly_bv, signOfBit_true, signOfBit_false, bitToReal_true, bitToReal_false]
    exact ⟨fun ⟨h0, h1, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith,
      by linarith⟩⟩
  have mkAdj (A B : N.FullDimCell) (a b qx qy : ℝ) (z₁ z₂ : Fin N.inputDim → ℝ)
      (h1 : ∀ x ∈ A.1, a * x r0 + b * x r1 ≤ 0) (h2 : ∀ x ∈ B.1, 0 ≤ a * x r0 + b * x r1)
      (heq : ∀ x, (x ∈ A.1 ∧ a * x r0 + b * x r1 = 0) ↔ (x ∈ B.1 ∧ a * x r0 + b * x r1 = 0))
      (hp : mkPt2 0 0 ∈ A.1) (hq : mkPt2 qx qy ∈ A.1)
      (hz1 : z₁ ∈ A.1) (hz1_lt : a * z₁ r0 + b * z₁ r1 < 0)
      (hz2 : z₂ ∈ B.1) (hz2_gt : 0 < a * z₂ r0 + b * z₂ r1)
      (hab : a ≠ 0 ∨ b ≠ 0 := by norm_num) (hqne : qx ≠ 0 ∨ qy ≠ 0 := by norm_num)
      (hq0 : a * qx + b * qy = 0 := by norm_num) : N.dualGraph.Adj A B := by
    refine sharesFacet_fin2_of_sep hi2 A.2.2 B.2.2 (linDual2 r0 r1 a b)
      (linDual2_ne_zero hr_ne hab) (fun x hx ↦ by rw [linDual2_apply]; exact h1 x hx)
      (fun x hx ↦ by rw [linDual2_apply]; exact h2 x hx)
      (by ext x; simpa [linDual2_apply] using heq x)
      ⟨hp, by rw [linDual2_apply, hmk0, hmk1]; ring⟩
      ⟨hq, by rw [linDual2_apply, hmk0, hmk1]; exact hq0⟩ ?_
      hz1 (by rw [linDual2_apply]; exact hz1_lt) hz2 (by rw [linDual2_apply]; exact hz2_gt)
    intro h; rcases hqne with hqx | hqy
    · exact hqx (by simpa [hmk0] using (congrFun h r0).symm)
    · exact hqy (by simpa [hmk1] using (congrFun h r1).symm)
  have h1a1b := mkAdj C1a C1b (-1) 1 1 1 x1a x1b (fun x hx ↦ by linarith [(hC1a x).mp hx])
    (fun x hx ↦ by linarith [(hC1b x).mp hx]) (fun x ↦ by simp only [hC1a, hC1b]; exact
      ⟨fun ⟨h, e⟩ ↦ ⟨⟨by linarith, by linarith, by linarith⟩, e⟩,
       fun ⟨h, e⟩ ↦ ⟨⟨by linarith, by linarith, by linarith⟩, e⟩⟩)
    ((hC1a _).mpr (by simp [hmk0, hmk1])) ((hC1a _).mpr (by simp [hmk0, hmk1]))
    ((hC1a _).mpr (by simp [x1a, hmk0, hmk1])) (by simp [x1a, hmk0, hmk1])
    ((hC1b _).mpr (by simp [x1b, hmk0, hmk1])) (by simp [x1b, hmk0, hmk1])
  have h1b2 := mkAdj C1b C2 (-1) 0 0 1 x1b x2 (fun x hx ↦ by linarith [(hC1b x).mp hx])
    (fun x hx ↦ by linarith [(hC2 x).mp hx]) (fun x ↦ by simp only [hC1b, hC2]; exact
      ⟨fun ⟨h, e⟩ ↦ ⟨⟨by linarith, h.2.1⟩, e⟩, fun ⟨h, e⟩ ↦ ⟨⟨by linarith, h.2, by linarith⟩, e⟩⟩)
    ((hC1b _).mpr (by simp [hmk0, hmk1])) ((hC1b _).mpr (by simp [hmk0, hmk1]))
    ((hC1b _).mpr (by simp [x1b, hmk0, hmk1])) (by simp [x1b, hmk0, hmk1])
    ((hC2 _).mpr (by simp [x2, hmk0, hmk1])) (by simp [x2, hmk0, hmk1])
  have h23 := mkAdj C2 C3 0 (-1) (-1) 0 x2 x3 (fun x hx ↦ by linarith [(hC2 x).mp hx])
    (fun x hx ↦ by linarith [(hC3 x).mp hx]) (fun x ↦ by simp only [hC2, hC3]; exact
      ⟨fun ⟨h, e⟩ ↦ ⟨⟨h.1, by linarith⟩, e⟩, fun ⟨h, e⟩ ↦ ⟨⟨h.1, by linarith⟩, e⟩⟩)
    ((hC2 _).mpr (by simp [hmk0, hmk1])) ((hC2 _).mpr (by simp [hmk0, hmk1]))
    ((hC2 _).mpr (by simp [x2, hmk0, hmk1])) (by simp [x2, hmk0, hmk1])
    ((hC3 _).mpr (by simp [x3, hmk0, hmk1])) (by simp [x3, hmk0, hmk1])
  have h34 := mkAdj C3 C4 1 0 0 (-1) x3 x4 (fun x hx ↦ by linarith [(hC3 x).mp hx])
    (fun x hx ↦ by linarith [(hC4 x).mp hx]) (fun x ↦ by simp only [hC3, hC4]; exact
      ⟨fun ⟨h, e⟩ ↦ ⟨⟨by linarith, h.2⟩, e⟩, fun ⟨h, e⟩ ↦ ⟨⟨by linarith, h.2⟩, e⟩⟩)
    ((hC3 _).mpr (by simp [hmk0, hmk1])) ((hC3 _).mpr (by simp [hmk0, hmk1]))
    ((hC3 _).mpr (by simp [x3, hmk0, hmk1])) (by simp [x3, hmk0, hmk1])
    ((hC4 _).mpr (by simp [x4, hmk0, hmk1])) (by simp [x4, hmk0, hmk1])
  have h41a := mkAdj C4 C1a 0 1 1 0 x4 x1a (fun x hx ↦ by linarith [(hC4 x).mp hx])
    (fun x hx ↦ by linarith [(hC1a x).mp hx]) (fun x ↦ by simp only [hC4, hC1a]; exact
      ⟨fun ⟨h, e⟩ ↦ ⟨⟨h.1, by linarith, by linarith⟩, e⟩, fun ⟨h, e⟩ ↦ ⟨⟨h.1, by linarith⟩, e⟩⟩)
    ((hC4 _).mpr (by simp [hmk0, hmk1])) ((hC4 _).mpr (by simp [hmk0, hmk1]))
    ((hC4 _).mpr (by simp [x4, hmk0, hmk1])) (by simp [x4, hmk0, hmk1])
    ((hC1a _).mpr (by simp [x1a, hmk0, hmk1])) (by simp [x1a, hmk0, hmk1])
  have hx3_int : x3 ∈ interior C3.1 := interior_maximal
    (show {z : Fin N.inputDim → ℝ | z r0 < 0 ∧ z r1 < 0} ⊆ _ from fun z hz ↦
      (hC3 z).mpr ⟨hz.1.le, hz.2.le⟩) ((isOpen_lt (continuous_apply r0) continuous_const).inter
    (isOpen_lt (continuous_apply r1) continuous_const)) (by simp [x3, hmk0, hmk1])
  have hx4_int : x4 ∈ interior C4.1 := interior_maximal
    (show {z : Fin N.inputDim → ℝ | 0 < z r0 ∧ z r1 < 0} ⊆ _ from fun z hz ↦
      (hC4 z).mpr ⟨hz.1.le, hz.2.le⟩) ((isOpen_lt continuous_const (continuous_apply r0)).inter
    (isOpen_lt (continuous_apply r1) continuous_const)) (by simp [x4, hmk0, hmk1])
  have hcell_pt (C : N.FullDimCell) (x : Fin N.inputDim → ℝ) (hx : x ∈ interior C.1)
      (b0 b1 b2 : Bool) (h0 : decide (0 < x r0) = b0) (h1 : decide (0 < x r1) = b1)
      (h2 : decide (0 < N.preActivation (0 : Fin 1).succ x k0) = b2) :
      N.cellBitVec C = bv b0 b1 b2 := by
    rw [N.cellBitVec_eq_of_mem_interior hx]; ext ⟨i, j⟩; fin_cases i <;> dsimp only
    · fin_cases j <;> dsimp only <;> rw [ReluFFNN.bitVec_apply]
      · change decide (0 < N.preActivation 0 x j0) = bv b0 b1 b2 n0; rw [hpre0 x j0]
        change decide (0 < x r0) = bv b0 b1 b2 n0; simpa [bv, n0] using h0
      · change decide (0 < N.preActivation 0 x j1) = bv b0 b1 b2 n1; rw [hpre0 x j1]
        change decide (0 < x r1) = if j1 = j0 then b0 else b1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; exact h1
    · fin_cases j; rw [ReluFFNN.bitVec_apply]; exact h2
  have hpre1_x3 : N.preActivation (0 : Fin 1).succ x3 k0 = 0 := by
    rw [ReluFFNN.preActivation_apply]
    have ho : N.layerOutput ((0 : Fin 1).succ.castSucc) x3 = 0 := by
      ext j; change N.layerOutput ((0 : Fin 2).succ) x3 j = 0
      rw [N.layerOutput_succ_apply_relu, hpre0 x3 j]; fin_cases j <;> dsimp only
      · exact Real.relu_of_nonpos (by change x3 r0 ≤ 0; dsimp only [x3]; rw [hmk0]; norm_num)
      · exact Real.relu_of_nonpos (by change x3 r1 ≤ 0; dsimp only [x3]; rw [hmk1]; norm_num)
    rw [ho, dotProduct_zero, zero_add]; rfl
  have hpre1_x4 : N.preActivation (0 : Fin 1).succ x4 k0 = 1 := by
    rw [ReluFFNN.preActivation_apply, fin2_dotProduct hhw]
    have ho (j : Fin (N.hiddenWidth 0)) : N.layerOutput ((0 : Fin 1).succ.castSucc) x4 j =
        Real.relu (x4 ⟨j.1, j.2⟩) := by
      change N.layerOutput ((0 : Fin 2).succ) x4 j = _
      rw [N.layerOutput_succ_apply_relu, hpre0]
    change 1 * N.layerOutput ((0 : Fin 1).succ.castSucc) x4 j0 +
      (-1) * N.layerOutput ((0 : Fin 1).succ.castSucc) x4 j1 + 0 = 1
    rw [ho j0, ho j1, show x4 ⟨j0.1, j0.2⟩ = x4 r0 from rfl,
      show x4 ⟨j1.1, j1.2⟩ = x4 r1 from rfl]; dsimp only [x4]; rw [hmk0, hmk1]
    norm_num [Real.relu_def]
  have hcell3 := hcell_pt C3 x3 hx3_int false false false
    (by simp [x3, hmk0]) (by simp [x3, hmk1]) (by rw [hpre1_x3]; norm_num)
  have hcell4 := hcell_pt C4 x4 hx4_int true false true
    (by simp [x4, hmk0]) (by simp [x4, hmk1]) (by rw [hpre1_x4]; norm_num)
  have huniv : (Finset.univ : Finset N.HiddenNode) = {n0, n1, n2} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [n0, n1, n2, j0, j1, k0]
  have hham : hammingDist (N.cellBitVec C3) (N.cellBitVec C4) = 2 := by
    rw [hcell3, hcell4, hammingDist, huniv, Finset.filter_insert,
      ite_eq_left_iff.mpr (fun h ↦ by simp [bv, n0] at h), Finset.filter_insert,
      ite_eq_right_iff.mpr (fun h ↦ by simp [bv, n1, show j1 ≠ j0 by decide] at h),
      Finset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ by simp [bv, n2] at h)]
    exact Finset.card_pair fun h ↦ by have := congrArg Sigma.fst h; norm_num [n0, n2] at this
  exact ⟨N, C3, C4, hw, h34, hham, SimpleGraph.dist_eq_one_iff_adj.mpr h34,
    not_isBipartite_of_fiveCycle h1a1b h1b2 h23 h34 h41a,
    not_isBipartite_of_fiveCycle (N.dualGraph_le_codimOneDualGraph h1a1b)
      (N.dualGraph_le_codimOneDualGraph h1b2) (N.dualGraph_le_codimOneDualGraph h23)
      (N.dualGraph_le_codimOneDualGraph h34) (N.dualGraph_le_codimOneDualGraph h41a)⟩

/-! ### 4. Discrepancy Counterexample 6: Disjoint Hamming-1 Cells (`L = 2`) -/

/-- **Discrepancy counterexample 6 (`L = 2` on `ℝ¹`, Hamming distance `1` with disjoint cells)**:
The network `width = ![1, 2, 1, 1]` with `W₁ = [[1], [1]]`, `b₁ = [0, 10]`, `W₂ = [[-2, 1]]`,
`b₂ = [-9]`, `W₃ = [[1]]`, `b₃ = [0]` has nonzero hidden weights and satisfies
`NoCodimOneDoubleZero` (its three hidden nodes vanish on the pairwise disjoint sets `{0}`,
`{-10}`, `{-1, 1}`), yet the full-dimensional cells `C₁ = [-10, -1]` and `C₂ = [1, ∞)` satisfy
`hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1` while `Disjoint C₁.1 C₂.1`,
`¬ N.SharesFacet C₁.1 C₂.1`, `¬ N.HasCodimOneInter C₁.1 C₂.1`,
and `N.dualGraph.dist C₁ C₂ ≠ 1`. -/
theorem exists_hammingDist_eq_one_disjoint_polyhedra :
    ∃ (N : ReluFFNN 2) (C₁ C₂ : N.FullDimCell),
      (∀ i j, N.hiddenWeight i j ≠ 0) ∧
      N.NoCodimOneDoubleZero ∧
      hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1 ∧
      Disjoint C₁.1 C₂.1 ∧
      ¬ N.SharesFacet C₁.1 C₂.1 ∧
      ¬ N.HasCodimOneInter C₁.1 C₂.1 ∧
      N.dualGraph.dist C₁ C₂ ≠ 1 := by
  let N : ReluFFNN 2 :=
    { width := ![1, 2, 1, 1], params := fun
        | ⟨0, _⟩ => ((!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ), (![0, 10] : Fin 2 → ℝ))
        | ⟨1, _⟩ => ((!![-2, 1] : Matrix (Fin 1) (Fin 2) ℝ), (![-9] : Fin 1 → ℝ))
        | ⟨2, _⟩ => ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) }
  let r0 : Fin N.inputDim := ⟨0, by decide⟩; let j0 : Fin (N.hiddenWidth 0) := ⟨0, by decide⟩
  let j1 : Fin (N.hiddenWidth 0) := ⟨1, by decide⟩
  let k0 : Fin (N.hiddenWidth (0 : Fin 1).succ) := ⟨0, by decide⟩
  let n0 : N.HiddenNode := ⟨0, j0⟩; let n1 : N.HiddenNode := ⟨0, j1⟩
  let n2 : N.HiddenNode := ⟨(0 : Fin 1).succ, k0⟩
  have hi1 : N.inputDim = 1 := rfl; have hhw : N.hiddenWidth 0 = 2 := rfl
  have hw : ∀ i j, N.hiddenWeight i j ≠ 0 := fun i j h0 ↦ by
    fin_cases i
    · fin_cases j <;> [have h := congrFun h0 r0; have h := congrFun h0 r0] <;>
        change (1 : ℝ) = 0 at h <;> norm_num at h
    · fin_cases j; have h := congrFun h0 j0; change (-2 : ℝ) = 0 at h; norm_num at h
  have hpre0 (z : Fin N.inputDim → ℝ) :
      N.preActivation 0 z j0 = z r0 ∧ N.preActivation 0 z j1 = z r0 + 10 := by
    refine ⟨?_, ?_⟩ <;> rw [ReluFFNN.preActivation_zero_apply, fin1_dotProduct hi1]
    · change 1 * z r0 + 0 = z r0; ring
    · change 1 * z r0 + 10 = z r0 + 10; ring
  have hpre1 (z : Fin N.inputDim → ℝ) : N.preActivation (0 : Fin 1).succ z k0 =
      -2 * Real.relu (z r0) + Real.relu (z r0 + 10) - 9 := by
    have ho (j : Fin (N.hiddenWidth 0)) : N.layerOutput ((0 : Fin 1).succ.castSucc) z j =
        Real.relu (N.preActivation 0 z j) := by
      change N.layerOutput ((0 : Fin 2).succ) z j = _; rw [N.layerOutput_succ_apply_relu]
    rw [ReluFFNN.preActivation_apply, fin2_dotProduct hhw]
    change (-2) * N.layerOutput ((0 : Fin 1).succ.castSucc) z j0 +
      1 * N.layerOutput ((0 : Fin 1).succ.castSucc) z j1 + (-9) = _
    rw [ho j0, ho j1, (hpre0 z).1, (hpre0 z).2]; ring
  have hgp : N.NoCodimOneDoubleZero := by
    intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hne S ⟨x, hxS⟩ hboth
    exfalso; have ⟨hx1, hx2⟩ := hboth x hxS
    have h01 (h0 : N.preActivation 0 x j0 = 0) (h1 : N.preActivation 0 x j1 = 0) : False := by
      rw [(hpre0 x).1] at h0; rw [(hpre0 x).2] at h1; linarith
    have h02 (h0 : N.preActivation 0 x j0 = 0) (h2 : N.preActivation (0 : Fin 1).succ x k0 = 0) :
        False := by rw [(hpre0 x).1] at h0; rw [hpre1 x, h0] at h2; norm_num [Real.relu_def] at h2
    have h12 (h1 : N.preActivation 0 x j1 = 0) (h2 : N.preActivation (0 : Fin 1).succ x k0 = 0) :
        False := by
      rw [(hpre0 x).2] at h1; rw [hpre1 x, show x r0 = -10 by linarith] at h2
      norm_num [Real.relu_def] at h2
    fin_cases i₁ <;> fin_cases i₂
    · fin_cases a₁ <;> fin_cases a₂ <;> first | exact hne rfl | exact h01 hx1 hx2 |
        exact h01 hx2 hx1
    · fin_cases a₁ <;> fin_cases a₂ <;> [exact h02 hx1 hx2; exact h12 hx1 hx2]
    · fin_cases a₁; fin_cases a₂ <;> [exact h02 hx2 hx1; exact h12 hx2 hx1]
    · fin_cases a₁; fin_cases a₂; exact hne rfl
  let s₁ : N.HiddenNode → Bool := fun p ↦ match p with | ⟨0, j⟩ => decide (j = j1) | _ => false
  let s₂ : N.HiddenNode → Bool := fun p ↦ match p with | ⟨0, _⟩ => true | _ => false
  have hpoly_gen (b0 : Bool) (s : N.HiddenNode → Bool) (hs0 : s n0 = b0) (hs1 : s n1 = true)
      (hs2 : s n2 = false) (x : Fin N.inputDim → ℝ) : x ∈ N.polyhedron s ↔
        signOfBit b0 * x r0 ≤ 0 ∧ -10 ≤ x r0 ∧ (1 - 2 * bitToReal b0) * x r0 + 1 ≤ 0 := by
    rw [ReluFFNN.mem_polyhedron_iff]
    have hw0 : N.effectiveHiddenWeight s (0 : Fin 1).castSucc = N.hiddenWeight 0 :=
      N.effectiveHiddenWeight_zero s
    have hb0 : N.effectiveHiddenBias s (0 : Fin 1).castSucc = N.hiddenBias 0 :=
      N.effectiveHiddenBias_zero s
    have hW1 : N.effectiveHiddenWeight s (0 : Fin 1).succ k0 r0 = 1 - 2 * bitToReal b0 := by
      rw [ReluFFNN.effectiveHiddenWeight_succ (L' := 1) N s 0, hw0, fin2_diag_mul hhw (r := r0)]
      change (-2) * bitToReal (s n0) * 1 + 1 * bitToReal (s n1) * 1 = _
      rw [hs0, hs1, bitToReal_true]; ring
    have hb1 : N.effectiveHiddenBias s (0 : Fin 1).succ k0 = 1 := by
      rw [ReluFFNN.effectiveHiddenBias_succ (L' := 1) N s 0, hb0, Pi.add_apply,
        fin2_diag_mulVec hhw]
      change (-2) * (bitToReal (s n0) * 0) + 1 * (bitToReal (s n1) * 10) + (-9) = 1
      rw [hs1, bitToReal_true]; ring
    have hc (j : Fin (N.hiddenWidth 0)) (b : Bool) (c : ℝ) (hs : s ⟨0, j⟩ = b)
        (hp : N.preActivation 0 x j = x r0 + c) : (N.constraintRow s ⟨0, j⟩ ⬝ᵥ x ≤
          N.constraintRHS s ⟨0, j⟩) ↔ signOfBit b * (x r0 + c) ≤ 0 := by
      rw [ReluFFNN.constraintRow_dotProduct_le_iff, ReluFFNN.effectiveHiddenWeight_zero,
        ReluFFNN.effectiveHiddenBias_zero, ← N.preActivation_zero_apply x j, hp, hs]
    have hc2 : (N.constraintRow s n2 ⬝ᵥ x ≤ N.constraintRHS s n2) ↔
        (1 - 2 * bitToReal b0) * x r0 + 1 ≤ 0 := by
      rw [show n2 = ⟨(0 : Fin 1).succ, k0⟩ from rfl, ReluFFNN.constraintRow_dotProduct_le_iff,
        show s ⟨(0 : Fin 1).succ, k0⟩ = false from hs2, signOfBit_false, one_mul,
        fin1_dotProduct hi1, hW1, hb1]
    have h0 := hc j0 b0 0 hs0 (by simpa using (hpre0 x).1)
    have h1 := hc j1 true 10 hs1 (hpre0 x).2; rw [signOfBit_true] at h1
    refine ⟨fun h ↦ ⟨by simpa using h0.mp (h n0), by linarith [h1.mp (h n1)], hc2.mp (h n2)⟩,
      fun ⟨a0, a1, a2⟩ ⟨i, j⟩ ↦ ?_⟩
    fin_cases i; · fin_cases j <;> [exact h0.mpr (by simpa using a0); exact h1.mpr (by linarith)]
    · fin_cases j; exact hc2.mpr a2
  have hpoly₁ (x : Fin N.inputDim → ℝ) : x ∈ N.polyhedron s₁ ↔ -10 ≤ x r0 ∧ x r0 ≤ -1 := by
    rw [hpoly_gen false s₁ (by decide) (by decide) rfl x, signOfBit_false, bitToReal_false]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1, by linarith⟩⟩
  have hpoly₂ (x : Fin N.inputDim → ℝ) : x ∈ N.polyhedron s₂ ↔ 1 ≤ x r0 := by
    rw [hpoly_gen true s₂ rfl rfl rfl x, signOfBit_true, bitToReal_true]
    exact ⟨fun ⟨_, _, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  let p₁ : Fin N.inputDim → ℝ := fun _ ↦ -5; let p₂ : Fin N.inputDim → ℝ := fun _ ↦ 2
  have hint₁ : p₁ ∈ interior (N.polyhedron s₁) := interior_maximal
    (show {z : Fin N.inputDim → ℝ | -10 < z r0 ∧ z r0 < -1} ⊆ _ from fun z hz ↦
      (hpoly₁ z).mpr ⟨hz.1.le, hz.2.le⟩) ((isOpen_lt continuous_const (continuous_apply r0)).inter
    (isOpen_lt (continuous_apply r0) continuous_const)) (by norm_num)
  have hint₂ : p₂ ∈ interior (N.polyhedron s₂) := interior_maximal
    (show {z : Fin N.inputDim → ℝ | 1 < z r0} ⊆ _ from fun z hz ↦ (hpoly₂ z).mpr hz.le)
    (isOpen_lt continuous_const (continuous_apply r0)) (by norm_num [p₂])
  let C₁ : N.FullDimCell := ⟨N.polyhedron s₁, ⟨s₁, rfl⟩, ⟨p₁, hint₁⟩⟩
  let C₂ : N.FullDimCell := ⟨N.polyhedron s₂, ⟨s₂, rfl⟩, ⟨p₂, hint₂⟩⟩
  have hcell_pt (C : N.FullDimCell) (v : ℝ) (hp : (fun _ : Fin N.inputDim ↦ v) ∈ interior C.1)
      (s : N.HiddenNode → Bool) (h0 : decide (0 < v) = s n0) (h1 : decide (0 < v + 10) = s n1)
      (h2 : decide (0 < -2 * Real.relu v + Real.relu (v + 10) - 9) = s n2) :
      N.cellBitVec C = s := by
    rw [N.cellBitVec_eq_of_mem_interior hp]; ext ⟨i, j⟩; fin_cases i <;> dsimp only
    · fin_cases j <;> dsimp only <;> rw [ReluFFNN.bitVec_apply]
      · change decide (0 < N.preActivation 0 _ j0) = s n0; rw [(hpre0 _).1]; exact h0
      · change decide (0 < N.preActivation 0 _ j1) = s n1; rw [(hpre0 _).2]; exact h1
    · fin_cases j; rw [ReluFFNN.bitVec_apply]
      change decide (0 < N.preActivation (0 : Fin 1).succ _ k0) = s n2; rw [hpre1]; exact h2
  have hcell₁ : N.cellBitVec C₁ = s₁ := hcell_pt C₁ (-5) hint₁ s₁
    (by rw [show s₁ n0 = false by decide]; norm_num)
    (by rw [show s₁ n1 = true by decide]; norm_num)
    (by rw [show s₁ n2 = false from rfl]; simp [Real.relu_def]; norm_num)
  have hcell₂ : N.cellBitVec C₂ = s₂ := hcell_pt C₂ 2 hint₂ s₂
    (by rw [show s₂ n0 = true from rfl]; norm_num)
    (by rw [show s₂ n1 = true from rfl]; norm_num)
    (by rw [show s₂ n2 = false from rfl]; simp [Real.relu_def]; norm_num)
  have huniv : (Finset.univ : Finset N.HiddenNode) = {n0, n1, n2} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [n0, n1, n2, j0, j1, k0]
  have hham : hammingDist (N.cellBitVec C₁) (N.cellBitVec C₂) = 1 := by
    rw [hcell₁, hcell₂, hammingDist, huniv, Finset.filter_insert,
      ite_eq_left_iff.mpr (fun h ↦ by simp [s₁, s₂, n0, show j0 ≠ j1 by decide] at h),
      Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ by simp [s₁, s₂, n1] at h),
      Finset.filter_singleton, ite_eq_right_iff.mpr (fun h ↦ by simp [s₁, s₂, n2] at h)]
    exact Finset.card_singleton n0
  have hdisj : Disjoint C₁.1 C₂.1 := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    linarith [(hpoly₁ x).mp hx1, (hpoly₂ x).mp hx2]
  have hno_facet : ¬ N.SharesFacet C₁.1 C₂.1 := fun ⟨_, _, hF1, hF2⟩ ↦ by
    obtain ⟨y, hy⟩ := (Convex.isFacet_iff.mp hF1).2.1
    exact (Set.disjoint_left.mp hdisj) ((Convex.isFace_iff.mp (Convex.isFacet_iff.mp
      hF1).1).subset hy) ((Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF2).1).subset hy)
  exact ⟨N, C₁, C₂, hw, hgp, hham, hdisj, hno_facet,
    fun ⟨_, ⟨y, hy1, hy2⟩, _⟩ ↦ (Set.disjoint_left.mp hdisj) hy1 hy2,
    fun h1 ↦ hno_facet (SimpleGraph.dist_eq_one_iff_adj.mp h1)⟩

/-! ### 5. Appendix B: 27-Region 2D Dictionary and Bipartition -/

private def bits6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5

private lemma hammingDist_fin6_eq (u v : Fin 6 → Bool) :
    hammingDist u v = (if u 0 == v 0 then 0 else 1) + (if u 1 == v 1 then 0 else 1) +
      (if u 2 == v 2 then 0 else 1) + (if u 3 == v 3 then 0 else 1) +
      (if u 4 == v 4 then 0 else 1) + (if u 5 == v 5 then 0 else 1) := by
  have hbit (a b : Bool) : (if a ≠ b then 1 else 0) = if a == b then 0 else 1 := by
    cases a <;> cases b <;> rfl
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_six]; simp only [hbit]

/-- Binary 6-bit activation vectors for the 27 polyhedral regions in Appendix B
(`\label{appendix:2Dpoly}`, Figure 6 `poly_decomp_with_dicts.png`), with index `0` denoting the
unlabeled center triangle `(1, 1, 1, 0, 0, 0)` and indices `1..26` matching Figure 6. -/
def appendix2DBitVec (i : Fin 27) : Fin 6 → Bool :=
  match i.1 with
  | 0  => bits6 true  true  true  false false false
  | 1  => bits6 true  true  false false false false
  | 2  => bits6 false true  false false false false
  | 3  => bits6 false true  true  false false false
  | 4  => bits6 false false true  false false false
  | 5  => bits6 true  false true  false false false
  | 6  => bits6 true  false false false false false
  | 7  => bits6 true  false true  false true  false
  | 8  => bits6 true  true  false false true  false
  | 9  => bits6 true  false true  true  false false
  | 10 => bits6 true  true  false true  false false
  | 11 => bits6 false true  false true  false false
  | 12 => bits6 false true  true  true  false false
  | 13 => bits6 false false true  true  false false
  | 14 => bits6 true  false false false true  false
  | 15 => bits6 false false true  true  true  false
  | 16 => bits6 true  false true  true  true  false
  | 17 => bits6 true  false false true  true  false
  | 18 => bits6 true  true  false true  true  false
  | 19 => bits6 false true  false true  true  false
  | 20 => bits6 false true  true  true  true  false
  | 21 => bits6 true  false false true  true  true
  | 22 => bits6 true  true  false true  true  true
  | 23 => bits6 false true  false true  true  true
  | 24 => bits6 false true  true  true  true  true
  | 25 => bits6 false false true  true  true  true
  | _  => bits6 true  false true  true  true  true

/-- The 27 bit-vectors of Figure 6 are pairwise distinct. -/
theorem injective_appendix2DBitVec : Function.Injective appendix2DBitVec := by decide

/-- Regions `22` and `23` of Figure 6 differ exclusively at bit `0` (`s_{1,1}`), hence have
Hamming distance `1` (`arXiv.tex` line 601). -/
theorem hammingDist_appendix2D_22_23 :
    hammingDist (appendix2DBitVec 22) (appendix2DBitVec 23) = 1 ∧
      ∀ j : Fin 6, appendix2DBitVec 22 j ≠ appendix2DBitVec 23 j ↔ j = 0 := by decide

/-- Hamming-1 dual graph on the 27 regions of Appendix B. -/
def appendix2DDualGraph : SimpleGraph (Fin 27) where
  Adj i j := hammingDist (appendix2DBitVec i) (appendix2DBitVec j) = 1
  symm := ⟨fun _ _ h ↦ by rwa [hammingDist_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

lemma appendix2DDualGraph_adj_iff (i j : Fin 27) :
    appendix2DDualGraph.Adj i j ↔ hammingDist (appendix2DBitVec i) (appendix2DBitVec j) = 1 :=
  Iff.rfl

/-- First part `V₁` (`|V₁| = 15`) of the Appendix B bipartition (`arXiv.tex` line 603). -/
def appendix2DV1 : Finset (Fin 27) := {0, 2, 4, 6, 7, 8, 9, 10, 12, 15, 17, 19, 22, 24, 26}
/-- Second part `V₂` (`|V₂| = 12`) of the Appendix B bipartition (`arXiv.tex` line 603). -/
def appendix2DV2 : Finset (Fin 27) := {1, 3, 5, 11, 13, 14, 16, 18, 20, 21, 23, 25}
theorem card_appendix2DV1 : appendix2DV1.card = 15 := by decide
theorem card_appendix2DV2 : appendix2DV2.card = 12 := by decide
theorem appendix2DV1_union_appendix2DV2 :
    (appendix2DV1 : Set (Fin 27)) ∪ (appendix2DV2 : Set (Fin 27)) = Set.univ := by
  ext i; simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]; revert i; decide

/-- Explicit bipartiteness of the Appendix B 27-region dual graph with parts `V₁` and `V₂`. -/
theorem isBipartiteWith_appendix2D :
    appendix2DDualGraph.IsBipartiteWith appendix2DV1 appendix2DV2 :=
  ⟨Finset.disjoint_coe.mpr (by decide), fun i j hij ↦
    (by decide : ∀ a b : Fin 27, hammingDist (appendix2DBitVec a) (appendix2DBitVec b) = 1 →
      (a ∈ appendix2DV1 ∧ b ∈ appendix2DV2) ∨ (a ∈ appendix2DV2 ∧ b ∈ appendix2DV1)) i j hij⟩

/-- `appendix2DDualGraph` is bipartite. -/
theorem isBipartite_appendix2DDualGraph : appendix2DDualGraph.IsBipartite :=
  isBipartiteWith_appendix2D.isBipartite

private def appendix2DAdjBool (i j : Fin 27) : Bool :=
  let b k := if appendix2DBitVec i k == appendix2DBitVec j k then 0 else 1
  decide (b 0 + b 1 + b 2 + b 3 + b 4 + b 5 = 1)

/-- Every planar facet-adjacent pair in Figure 6 (`poly_decomp_with_dicts.png`) is an edge of
`appendix2DDualGraph`. -/
theorem appendix2D_figure6_edges_mem_dualGraph :
    let edges : List (Fin 27 × Fin 27) := [(0, 1), (0, 3), (0, 5), (1, 2), (2, 3), (3, 4),
      (4, 5), (5, 6), (6, 1), (5, 7), (6, 14), (1, 8), (7, 14), (14, 8), (5, 9), (4, 13),
      (3, 12), (2, 11), (1, 10), (9, 13), (13, 12), (12, 11), (11, 10), (7, 16), (14, 17),
      (8, 18), (9, 16), (13, 15), (12, 20), (11, 19), (10, 18), (15, 16), (16, 17), (17, 18),
      (18, 19), (19, 20), (20, 15), (17, 21), (18, 22), (19, 23), (20, 24), (15, 25), (16, 26),
      (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (26, 21)]
    ∀ p ∈ edges, appendix2DDualGraph.Adj p.1 p.2 := by
  intro edges p hp; rw [appendix2DDualGraph_adj_iff, hammingDist_fin6_eq]
  exact of_decide_eq_true (List.all_eq_true.mp (rfl : edges.all
    (fun q ↦ appendix2DAdjBool q.1 q.2) = true) p hp)

end Papers.arxiv_2306_17418
