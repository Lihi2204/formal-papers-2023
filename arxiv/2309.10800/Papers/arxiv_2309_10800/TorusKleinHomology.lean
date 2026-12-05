module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Xianfeng David Gu,
   Tzu-Chieh Wei, "Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach",
   arXiv:2309.10800, https://arxiv.org/abs/2309.10800. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import Papers.arxiv_2309_10800.TorusKlein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact First and Second Betti Numbers of `torusOrKlein M x`

This module computes the exact singular Betti numbers `β₁` and `β₂` (via
`TauCeti.bettiNumber` and the discrete Hodge / ordered-simplicial comparison from
`SimplicialHodge.lean`) for the flat 6-regular closed connected triangulated 2-manifolds
`torusOrKlein M x` (`M ≥ 3`):

- **Torus (`x = fun _ => false`)**: `β₂(T²) = 1` and `β₁(T²) = 2` (`bettiNumber_one_torus`).
- **Klein bottle (`x = Cslib.Quantum.marked z`)**: `β₂(K²) = 0` and `β₁(K²) = 1`
  (`bettiNumber_one_klein`).

Both proofs use the wrap-independent local orientation sign table `stripSign` across every
strip `i : Fin M`, which uniquely determines every 2-cycle `c ∈ ker ∂₂` strip-by-strip and
forces a sign flip `a_{i+1} = -a_i` precisely across twisted strips (`x i = true`).
-/

public section

namespace Papers.arxiv_2309_10800

noncomputable section

section TorusKleinBettiComputation

/-- Exact orientation sign of triangle `(i, j, isNeg)` in a strip with twist bit `b` (independent
of whether `i = M - 1` wraps around!). -/
def stripSign (b : Bool) (j : Fin 3) (isNeg : Bool) : ℝ :=
  match j, isNeg with
  | 0, false => 1
  | 0, true => -1
  | 1, false => 1
  | 1, true => if b then 1 else -1
  | 2, false => -1
  | 2, true => 1

/-- Compute the boundary coefficient `boundaryCell ℝ c d` by finding which vertex of the
3-element face `c` is omitted by the 2-element edge `d`. -/
private lemma boundaryCell_of_subset_card3 {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι}
    (c : AbstractSimplicialComplex.RealizationCell K 2)
    (d : AbstractSimplicialComplex.RealizationCell K 1)
    {u v w : ι} (huv : u < v) (hvw : v < w) (hc : c.1.1 = {u, v, w}) :
    (d.1.1 = {v, w} → TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d = 1) ∧
    (d.1.1 = {u, w} → TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d = -1) ∧
    (d.1.1 = {u, v} → TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d = 1) := by
  have huw : u < w := lt_trans huv hvw
  have hv0 : c.vertexEmbedding 0 = u := by
    have hmem := c.vertexEmbedding_mem 0
    rw [hc] at hmem
    have hle : ∀ z ∈ ({u, v, w} : Finset ι), c.vertexEmbedding 0 ≤ z := by
      intro z hz
      rw [← hc, ← c.image_vertexEmbedding] at hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact c.strictMono_vertexEmbedding.monotone (Fin.zero_le k)
    exact le_antisymm (hle u (by simp)) (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact le_rfl
      · exact huv.le
      · exact huw.le)
  have hv2 : c.vertexEmbedding 2 = w := by
    have hmem := c.vertexEmbedding_mem 2
    rw [hc] at hmem
    have hge : ∀ z ∈ ({u, v, w} : Finset ι), z ≤ c.vertexEmbedding 2 := by
      intro z hz
      rw [← hc, ← c.image_vertexEmbedding] at hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact c.strictMono_vertexEmbedding.monotone (by fin_cases k <;> decide)
    exact le_antisymm (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact huw.le
      · exact hvw.le
      · exact le_rfl) (hge w (by simp))
  have hv1 : c.vertexEmbedding 1 = v := by
    have hmem := c.vertexEmbedding_mem 1
    rw [hc] at hmem
    have hlt0 : u < c.vertexEmbedding 1 := by
      rw [← hv0]; exact c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
    have hlt2 : c.vertexEmbedding 1 < w := by
      rw [← hv2]; exact c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd h hlt0.ne'
    · exact h
    · exact absurd h hlt2.ne
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hface : d = c.face 0 := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [hd, AbstractSimplicialComplex.RealizationCell.face_val, hc, hv0]
      ext z; simp [huv.ne, huw.ne]
    rw [hface, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    norm_num
  · intro hd
    have hface : d = c.face 1 := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [hd, AbstractSimplicialComplex.RealizationCell.face_val, hc, hv1]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ⟨huv.ne, Or.inl rfl⟩
        · exact ⟨hvw.ne', Or.inr (Or.inr rfl)⟩
      · rintro ⟨hn, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hn
        · exact Or.inr rfl
    rw [hface, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    norm_num
  · intro hd
    have hface : d = c.face 2 := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [hd, AbstractSimplicialComplex.RealizationCell.face_val, hc, hv2]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ⟨huw.ne, Or.inl rfl⟩
        · exact ⟨hvw.ne, Or.inr (Or.inl rfl)⟩
      · rintro ⟨hn, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hn
    rw [hface, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    norm_num

private lemma tkv_lt_of_fst_lt {M : ℕ} {i₁ i₂ : Fin M} {j₁ j₂ : Fin 3} (h : i₁ < i₂) :
    tkv i₁ j₁ < tkv i₂ j₂ :=
  Prod.Lex.lt_iff.mpr (Or.inl h)

private lemma tkv_lt_of_snd_lt {M : ℕ} {i : Fin M} {j₁ j₂ : Fin 3} (h : j₁ < j₂) :
    tkv i j₁ < tkv i j₂ :=
  Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩)

private lemma fin3_01 : (0 : Fin 3) < 1 := by decide
private lemma fin3_12 : (1 : Fin 3) < 2 := by decide
private lemma fin3_02 : (0 : Fin 3) < 2 := by decide

/-- Unified boundary-coefficient formula for any triangle with two vertices `{a, b}` (`a < b`) in
ring `i` and one vertex `k` in ring `i'` (`i ≠ i'`), handling both `i < i'` and `i' < i`. -/
private lemma boundaryCell_pair_left {M : ℕ} {K : AbstractSimplicialComplex (TKVert M)}
    (c : AbstractSimplicialComplex.RealizationCell K 2)
    (d : AbstractSimplicialComplex.RealizationCell K 1)
    {i i' : Fin M} {a b k : Fin 3} (hne : i ≠ i') (hab : a < b)
    (hc : c.1.1 = {tkv i a, tkv i b, tkv i' k}) :
    (d.1.1 = {tkv i a, tkv i b} →
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d = 1) ∧
    (d.1.1 = {tkv i b, tkv i' k} →
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d = if i < i' then 1 else -1) ∧
    (d.1.1 = {tkv i a, tkv i' k} →
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d = if i < i' then -1 else 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := boundaryCell_of_subset_card3 c d (tkv_lt_of_snd_lt hab) (tkv_lt_of_fst_lt hlt) hc
    refine ⟨h.2.2, fun hd => ?_, fun hd => ?_⟩
    · rw [h.1 hd]; simp [hlt]
    · rw [h.2.1 hd]; simp [hlt]
  · have hc' : c.1.1 = {tkv i' k, tkv i a, tkv i b} := by
      rw [hc]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have h := boundaryCell_of_subset_card3 c d (tkv_lt_of_fst_lt hgt) (tkv_lt_of_snd_lt hab) hc'
    have hnot : ¬ i < i' := not_lt.mpr hgt.le
    refine ⟨h.1, fun hd => ?_, fun hd => ?_⟩
    · have hd' : d.1.1 = {tkv i' k, tkv i b} := by
        rw [hd]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [h.2.1 hd']; simp [hnot]
    · have hd' : d.1.1 = {tkv i' k, tkv i a} := by
        rw [hd]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [h.2.2 hd']; simp [hnot]

private lemma tkBoundary_diag {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    (i : Fin M) (j : Fin 3) :
    stripSign (x i) j false *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 2)) +
    stripSign (x i) j true *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, j, true)) (tkEdgeCell hM x (i, j, 2)) = 0 := by
  have hne : i ≠ i + 1 := tk_fin_ne_add_one hM i
  have hflip : (i + 1 < i) ↔ ¬ (i < i + 1) :=
    ⟨fun h1 h2 => lt_asymm h1 h2, fun h => (lt_or_gt_of_ne hne).resolve_left h⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  cases hx : x i <;> rcases hj with rfl | rfl | rfl
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, false))
      (tkEdgeCell hM x (i, 0, 2)) hne fin3_01 (k := 0) (by simp [tkFace_false, hx])).2.1
      (by simp [tkEdge_diag, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, true))
      (tkEdgeCell hM x (i, 0, 2)) hne.symm fin3_01 (k := 1)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.2 (by ext z; simp [tkEdge_diag, hx]; tauto)
    rw [h1, h2]; by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, false))
      (tkEdgeCell hM x (i, 1, 2)) hne fin3_12 (k := 1) (by simp [tkFace_false, hx])).2.1
      (by simp [tkEdge_diag, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, true))
      (tkEdgeCell hM x (i, 1, 2)) hne.symm fin3_12 (k := 2)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.2 (by ext z; simp [tkEdge_diag, hx]; tauto)
    rw [h1, h2]; by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, false))
      (tkEdgeCell hM x (i, 2, 2)) hne fin3_02 (k := 2)
      (by ext z; simp [tkFace_false, hx]; tauto)).2.2 (by simp [tkEdge_diag, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, true))
      (tkEdgeCell hM x (i, 2, 2)) hne.symm fin3_02 (k := 0)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.1 (by ext z; simp [tkEdge_diag, hx]; tauto)
    rw [h1, h2]; by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have hsw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, false))
      (tkEdgeCell hM x (i, 0, 2)) hne fin3_01 (k := 0)
      (by simp [tkFace_false, hx, hsw0])).2.1 (by simp [tkEdge_diag, hx, hsw0])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, true))
      (tkEdgeCell hM x (i, 0, 2)) hne.symm fin3_02 (k := 1)
      (by ext z; simp [tkFace_true, hx, hsw0]; tauto)).2.2
      (by ext z; simp [tkEdge_diag, hx, hsw0]; tauto)
    rw [h1, h2]; by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, false))
      (tkEdgeCell hM x (i, 1, 2)) hne fin3_12 (k := 2)
      (by simp [tkFace_false, hx])).2.1 (by simp [tkEdge_diag, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, true))
      (tkEdgeCell hM x (i, 1, 2)) hne.symm fin3_12 (k := 2)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.1
      (by ext z; simp [tkEdge_diag, hx]; tauto)
    rw [h1, h2]; by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, false))
      (tkEdgeCell hM x (i, 2, 2)) hne fin3_02 (k := 1)
      (by ext z; simp [tkFace_false, hx]; tauto)).2.2 (by simp [tkEdge_diag, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, true))
      (tkEdgeCell hM x (i, 2, 2)) hne.symm fin3_01 (k := 0)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.1
      (by ext z; simp [tkEdge_diag, hx]; tauto)
    rw [h1, h2]; by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]

private lemma tkBoundary_vert {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    (i : Fin M) (j : Fin 3) :
    stripSign (x i) j false *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 1)) +
    stripSign (x i) (j - 1) true *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, j - 1, true)) (tkEdgeCell hM x (i, j, 1)) = 0 := by
  have hne : i ≠ i + 1 := tk_fin_ne_add_one hM i
  have hflip : (i + 1 < i) ↔ ¬ (i < i + 1) :=
    ⟨fun h1 h2 => lt_asymm h1 h2, fun h => (lt_or_gt_of_ne hne).resolve_left h⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  cases hx : x i <;> rcases hj with rfl | rfl | rfl
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, false))
      (tkEdgeCell hM x (i, 0, 1)) hne fin3_01 (k := 0) (by simp [tkFace_false, hx])).2.2
      (by simp [tkEdge_vert, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, true))
      (tkEdgeCell hM x (i, 0, 1)) hne.symm fin3_02 (k := 0)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.2 (by ext z; simp [tkEdge_vert, hx]; tauto)
    rw [show (0 : Fin 3) - 1 = 2 by decide, h1, h2]
    by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, false))
      (tkEdgeCell hM x (i, 1, 1)) hne fin3_12 (k := 1) (by simp [tkFace_false, hx])).2.2
      (by simp [tkEdge_vert, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, true))
      (tkEdgeCell hM x (i, 1, 1)) hne.symm fin3_01 (k := 1)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.1 (by ext z; simp [tkEdge_vert, hx]; tauto)
    rw [show (1 : Fin 3) - 1 = 0 by decide, h1, h2]
    by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, false))
      (tkEdgeCell hM x (i, 2, 1)) hne fin3_02 (k := 2)
      (by ext z; simp [tkFace_false, hx]; tauto)).2.1 (by simp [tkEdge_vert, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, true))
      (tkEdgeCell hM x (i, 2, 1)) hne.symm fin3_12 (k := 2)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.1 (by ext z; simp [tkEdge_vert, hx]; tauto)
    rw [show (2 : Fin 3) - 1 = 1 by decide, h1, h2]
    by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have hsw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, false))
      (tkEdgeCell hM x (i, 0, 1)) hne fin3_01 (k := 0)
      (by simp [tkFace_false, hx, hsw0])).2.2 (by simp [tkEdge_vert, hx, hsw0])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, true))
      (tkEdgeCell hM x (i, 0, 1)) hne.symm fin3_01 (k := 0)
      (by ext z; simp [tkFace_true, hx, hsw0]; tauto)).2.2
      (by ext z; simp [tkEdge_vert, hx, hsw0]; tauto)
    rw [show (0 : Fin 3) - 1 = 2 by decide, h1, h2]
    by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, false))
      (tkEdgeCell hM x (i, 1, 1)) hne fin3_12 (k := 2)
      (by simp [tkFace_false, hx])).2.2 (by simp [tkEdge_vert, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, true))
      (tkEdgeCell hM x (i, 1, 1)) hne.symm fin3_02 (k := 1)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.1
      (by ext z; simp [tkEdge_vert, hx]; tauto)
    rw [show (1 : Fin 3) - 1 = 0 by decide, h1, h2]
    by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, false))
      (tkEdgeCell hM x (i, 2, 1)) hne fin3_02 (k := 1)
      (by ext z; simp [tkFace_false, hx]; tauto)).2.1 (by simp [tkEdge_vert, hx])
    have h2 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, true))
      (tkEdgeCell hM x (i, 2, 1)) hne.symm fin3_12 (k := 2)
      (by ext z; simp [tkFace_true, hx]; tauto)).2.2
      (by ext z; simp [tkEdge_vert, hx]; tauto)
    rw [show (2 : Fin 3) - 1 = 1 by decide, h1, h2]
    by_cases hlt : i < i + 1 <;> simp [hlt, hflip, stripSign]

private lemma tkBoundary_ring_pos {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    (i : Fin M) (j : Fin 3) :
    stripSign (x i) j false *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 0)) =
      if j = 2 then -1 else 1 := by
  have hne : i ≠ i + 1 := tk_fin_ne_add_one hM i
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, false))
      (tkEdgeCell hM x (i, 0, 0)) hne fin3_01 (k := stripPerm (x i) 0)
      (by simp [tkFace_false])).1 (by simp [tkEdge_ring])
    rw [h1]; simp [stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, false))
      (tkEdgeCell hM x (i, 1, 0)) hne fin3_12 (k := stripPerm (x i) 1)
      (by simp [tkFace_false])).1 (by simp [tkEdge_ring])
    rw [h1]; simp [stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, false))
      (tkEdgeCell hM x (i, 2, 0)) hne fin3_02 (k := stripPerm (x i) 2)
      (by ext z; simp [tkFace_false]; tauto)).1 (by ext z; simp [tkEdge_ring]; tauto)
    rw [h1]; simp [stripSign]

private lemma tkBoundary_ring_neg {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    (i : Fin M) (j : Fin 3) :
    stripSign (x i) (ringPartner (x i) j) true *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, ringPartner (x i) j, true)) (tkEdgeCell hM x (i + 1, j, 0)) =
      (if x i then 1 else -1) * (if j = 2 then -1 else 1) := by
  have hne : i ≠ i + 1 := tk_fin_ne_add_one hM i
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  cases hx : x i <;> rcases hj with rfl | rfl | rfl
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, true))
      (tkEdgeCell hM x (i + 1, 0, 0)) hne.symm fin3_01 (k := 1)
      (by ext z; simp [tkFace_true, hx]; tauto)).1 (by simp [tkEdge_ring])
    rw [show ringPartner false 0 = 0 by decide, h1]; simp [stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, true))
      (tkEdgeCell hM x (i + 1, 1, 0)) hne.symm fin3_12 (k := 2)
      (by ext z; simp [tkFace_true, hx]; tauto)).1 (by simp [tkEdge_ring])
    rw [show ringPartner false 1 = 1 by decide, h1]; simp [stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, true))
      (tkEdgeCell hM x (i + 1, 2, 0)) hne.symm fin3_02 (k := 0)
      (by ext z; simp [tkFace_true, hx]; tauto)).1 (by ext z; simp [tkEdge_ring]; tauto)
    rw [show ringPartner false 2 = 2 by decide, h1]; simp [stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 2, true))
      (tkEdgeCell hM x (i + 1, 0, 0)) hne.symm fin3_01 (k := 0)
      (by ext z; simp [tkFace_true, hx]; tauto)).1 (by simp [tkEdge_ring])
    rw [show ringPartner true 0 = 2 by decide, h1]; simp [stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 1, true))
      (tkEdgeCell hM x (i + 1, 1, 0)) hne.symm fin3_12 (k := 2)
      (by ext z; simp [tkFace_true, hx]; tauto)).1 (by simp [tkEdge_ring])
    rw [show ringPartner true 1 = 1 by decide, h1]; simp [stripSign]
  · have h1 := (boundaryCell_pair_left (tkFaceCell hM x (i, 0, true))
      (tkEdgeCell hM x (i + 1, 2, 0)) hne.symm fin3_02 (k := 1)
      (by ext z; simp [tkFace_true, hx]; tauto)).1 (by ext z; simp [tkEdge_ring]; tauto)
    rw [show ringPartner true 2 = 0 by decide, h1]; simp [stripSign]

private lemma boundary_apply_at_edge {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    (c : TauCeti.OrderedSimplicialChain (torusOrKlein M x) ℝ 2)
    (e : TKEdgeIdx M) :
    (TauCeti.OrderedSimplicialChain.boundary (K := torusOrKlein M x) ℝ 1 c)
      (tkEdgeCell hM x e) =
    ∑ p : TKFaceIdx M,
      c (tkFaceCell hM x p) *
        TauCeti.OrderedSimplicialChain.boundaryCell ℝ (tkFaceCell hM x p) (tkEdgeCell hM x e) := by
  have : Fintype (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 2) :=
    Fintype.ofEquiv _ (tkFaceEquiv hM x)
  have hsum : c = ∑ f : AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 2,
      Finsupp.single f (c f) := by
    ext f
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single f]
    · simp
    · intro g _ hg; simp [Finsupp.single_eq_of_ne (Ne.symm hg)]
    · simp
  conv_lhs => rw [hsum, map_sum, Finsupp.finsetSum_apply]
  rw [← Fintype.sum_equiv (tkFaceEquiv hM x) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [tkFaceEquiv_apply]
  have hsmul : Finsupp.single (tkFaceCell hM x p) (c (tkFaceCell hM x p)) =
      c (tkFaceCell hM x p) • Finsupp.single (tkFaceCell hM x p) 1 := by
    ext g; by_cases h : tkFaceCell hM x p = g <;> simp [h]
  rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul,
    TauCeti.OrderedSimplicialChain.boundary_single_one]

private lemma boundary_two_terms {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    (c : TauCeti.OrderedSimplicialChain (torusOrKlein M x) ℝ 2)
    (e : TKEdgeIdx M) (p₁ p₂ : TKFaceIdx M) (hne : p₁ ≠ p₂)
    (hinc : ∀ p : TKFaceIdx M, tkEdge x e ⊆ tkFace x p ↔ p = p₁ ∨ p = p₂) :
    (TauCeti.OrderedSimplicialChain.boundary (K := torusOrKlein M x) ℝ 1 c)
      (tkEdgeCell hM x e) =
    c (tkFaceCell hM x p₁) *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ (tkFaceCell hM x p₁) (tkEdgeCell hM x e) +
    c (tkFaceCell hM x p₂) *
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ (tkFaceCell hM x p₂) (tkEdgeCell hM x e) := by
  rw [boundary_apply_at_edge hM x c e]
  rw [← Finset.sum_subset (Finset.subset_univ ({p₁, p₂} : Finset (TKFaceIdx M)))]
  · rw [Finset.sum_pair hne]
  · intro p _ hp
    have hnot : ¬ (tkEdge x e ⊆ tkFace x p) := by
      rw [hinc p]
      simpa [Finset.mem_insert, Finset.mem_singleton] using hp
    have h0 := TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ
      (tkFaceCell hM x p) (tkEdgeCell hM x e) (by simpa using hnot)
    rw [h0, mul_zero]

private lemma stripSign_sq (b : Bool) (j : Fin 3) (isNeg : Bool) :
    stripSign b j isNeg * stripSign b j isNeg = 1 := by
  cases b <;> fin_cases j <;> cases isNeg <;> norm_num [stripSign]

private lemma boundaryCell_ne_zero_of_subset {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    {p : TKFaceIdx M} {e : TKEdgeIdx M} (hsub : tkEdge x e ⊆ tkFace x p) :
    TauCeti.OrderedSimplicialChain.boundaryCell ℝ (tkFaceCell hM x p) (tkEdgeCell hM x e) ≠ 0 :=
  (TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℝ
    (tkFaceCell hM x p) (tkEdgeCell hM x e)).mpr (by simpa using hsub)

/-- Every 2-cycle `c ∈ ker ∂₂` on `torusOrKlein M x` is determined within strip `i` by a single
scalar `a_i := c(T⁺_{i,0})` via `c(T_{i, j, b}) = stripSign (x i) j b * a_i`, and across ring
`i + 1` satisfies `a_{i+1} = (if x i then -1 else 1) * a_i`. -/
private lemma two_cycle_propagation {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    {c : TauCeti.OrderedSimplicialChain (torusOrKlein M x) ℝ 2}
    (hc : TauCeti.OrderedSimplicialChain.boundary (K := torusOrKlein M x) ℝ 1 c = 0) :
    (∀ (i : Fin M) (j : Fin 3) (b : Bool),
      c (tkFaceCell hM x (i, j, b)) =
        stripSign (x i) j b * c (tkFaceCell hM x (i, 0, false))) ∧
    (∀ i : Fin M,
      c (tkFaceCell hM x (i + 1, 0, false)) =
        (if x i then -1 else 1) * c (tkFaceCell hM x (i, 0, false))) := by
  have hdiag : ∀ (i : Fin M) (j : Fin 3),
      c (tkFaceCell hM x (i, j, true)) =
        stripSign (x i) j true * stripSign (x i) j false *
          c (tkFaceCell hM x (i, j, false)) := by
    intro i j
    have h0 : (TauCeti.OrderedSimplicialChain.boundary (K := torusOrKlein M x) ℝ 1 c)
        (tkEdgeCell hM x (i, j, 2)) = 0 := by rw [hc]; rfl
    rw [boundary_two_terms hM x c (i, j, 2) (i, j, false) (i, j, true) (by simp)
      (fun p => tkEdge_subset_tkFace_iff hM x (i, j, 2) p)] at h0
    have hd := tkBoundary_diag hM x i j
    have hb2 : TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, j, true)) (tkEdgeCell hM x (i, j, 2)) ≠ 0 :=
      boundaryCell_ne_zero_of_subset hM x
        ((tkEdge_subset_tkFace_iff hM x (i, j, 2) (i, j, true)).mpr (Or.inr rfl))
    have hmul : (c (tkFaceCell hM x (i, j, true)) -
        stripSign (x i) j true * stripSign (x i) j false * c (tkFaceCell hM x (i, j, false))) *
        TauCeti.OrderedSimplicialChain.boundaryCell ℝ
          (tkFaceCell hM x (i, j, true)) (tkEdgeCell hM x (i, j, 2)) = 0 := by
      have hsub : TauCeti.OrderedSimplicialChain.boundaryCell ℝ
            (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 2)) =
          -(stripSign (x i) j false * stripSign (x i) j true) *
            TauCeti.OrderedSimplicialChain.boundaryCell ℝ
              (tkFaceCell hM x (i, j, true)) (tkEdgeCell hM x (i, j, 2)) := by
        have hs1 := stripSign_sq (x i) j false
        linear_combination stripSign (x i) j false * hd -
          hs1 * TauCeti.OrderedSimplicialChain.boundaryCell ℝ
            (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 2))
      linear_combination h0 - c (tkFaceCell hM x (i, j, false)) * hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb2)
  have hvert : ∀ (i : Fin M) (j : Fin 3),
      c (tkFaceCell hM x (i, j, false)) =
        stripSign (x i) j false * stripSign (x i) (j - 1) true *
          c (tkFaceCell hM x (i, j - 1, true)) := by
    intro i j
    have h0 : (TauCeti.OrderedSimplicialChain.boundary (K := torusOrKlein M x) ℝ 1 c)
        (tkEdgeCell hM x (i, j, 1)) = 0 := by rw [hc]; rfl
    rw [boundary_two_terms hM x c (i, j, 1) (i, j, false) (i, j - 1, true) (by simp)
      (fun p => tkEdge_subset_tkFace_iff hM x (i, j, 1) p)] at h0
    have hv := tkBoundary_vert hM x i j
    have hb1 : TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 1)) ≠ 0 :=
      boundaryCell_ne_zero_of_subset hM x
        ((tkEdge_subset_tkFace_iff hM x (i, j, 1) (i, j, false)).mpr (Or.inl rfl))
    have hmul : (c (tkFaceCell hM x (i, j, false)) -
        stripSign (x i) j false * stripSign (x i) (j - 1) true *
          c (tkFaceCell hM x (i, j - 1, true))) *
        TauCeti.OrderedSimplicialChain.boundaryCell ℝ
          (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 1)) = 0 := by
      have hsub : TauCeti.OrderedSimplicialChain.boundaryCell ℝ
            (tkFaceCell hM x (i, j - 1, true)) (tkEdgeCell hM x (i, j, 1)) =
          -(stripSign (x i) (j - 1) true * stripSign (x i) j false) *
            TauCeti.OrderedSimplicialChain.boundaryCell ℝ
              (tkFaceCell hM x (i, j, false)) (tkEdgeCell hM x (i, j, 1)) := by
        have hs2 := stripSign_sq (x i) (j - 1) true
        linear_combination stripSign (x i) (j - 1) true * hv -
          hs2 * TauCeti.OrderedSimplicialChain.boundaryCell ℝ
            (tkFaceCell hM x (i, j - 1, true)) (tkEdgeCell hM x (i, j, 1))
      linear_combination h0 - c (tkFaceCell hM x (i, j - 1, true)) * hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb1)
  have hstrip : ∀ (i : Fin M) (j : Fin 3) (b : Bool),
      c (tkFaceCell hM x (i, j, b)) =
        stripSign (x i) j b * c (tkFaceCell hM x (i, 0, false)) := by
    intro i j b
    have h0f : c (tkFaceCell hM x (i, 0, false)) =
        stripSign (x i) 0 false * c (tkFaceCell hM x (i, 0, false)) := by
      simp [stripSign]
    have h0t : c (tkFaceCell hM x (i, 0, true)) =
        stripSign (x i) 0 true * c (tkFaceCell hM x (i, 0, false)) := by
      rw [hdiag i 0]; simp [stripSign]
    have h1f : c (tkFaceCell hM x (i, 1, false)) =
        stripSign (x i) 1 false * c (tkFaceCell hM x (i, 0, false)) := by
      have hv1 := hvert i 1
      change c (tkFaceCell hM x (i, 1, false)) =
        stripSign (x i) 1 false * stripSign (x i) 0 true * c (tkFaceCell hM x (i, 0, true)) at hv1
      rw [hv1, h0t]
      have hs := stripSign_sq (x i) 0 true
      linear_combination stripSign (x i) 1 false * c (tkFaceCell hM x (i, 0, false)) * hs
    have h1t : c (tkFaceCell hM x (i, 1, true)) =
        stripSign (x i) 1 true * c (tkFaceCell hM x (i, 0, false)) := by
      rw [hdiag i 1, h1f]
      have hs := stripSign_sq (x i) 1 false
      linear_combination stripSign (x i) 1 true * c (tkFaceCell hM x (i, 0, false)) * hs
    have h2f : c (tkFaceCell hM x (i, 2, false)) =
        stripSign (x i) 2 false * c (tkFaceCell hM x (i, 0, false)) := by
      have hv2 := hvert i 2
      change c (tkFaceCell hM x (i, 2, false)) =
        stripSign (x i) 2 false * stripSign (x i) 1 true * c (tkFaceCell hM x (i, 1, true)) at hv2
      rw [hv2, h1t]
      have hs := stripSign_sq (x i) 1 true
      linear_combination stripSign (x i) 2 false * c (tkFaceCell hM x (i, 0, false)) * hs
    have h2t : c (tkFaceCell hM x (i, 2, true)) =
        stripSign (x i) 2 true * c (tkFaceCell hM x (i, 0, false)) := by
      rw [hdiag i 2, h2f]
      have hs := stripSign_sq (x i) 2 false
      linear_combination stripSign (x i) 2 true * c (tkFaceCell hM x (i, 0, false)) * hs
    fin_cases j <;> cases b <;> assumption
  refine ⟨hstrip, ?_⟩
  intro i
  have h0 : (TauCeti.OrderedSimplicialChain.boundary (K := torusOrKlein M x) ℝ 1 c)
      (tkEdgeCell hM x (i + 1, 0, 0)) = 0 := by rw [hc]; rfl
  have hsub : ∀ p : TKFaceIdx M, tkEdge x (i + 1, 0, 0) ⊆ tkFace x p ↔
      p = (i + 1, 0, false) ∨ p = (i, ringPartner (x i) 0, true) := by
    intro p
    simpa [add_sub_cancel_right] using tkEdge_subset_tkFace_iff hM x (i + 1, 0, 0) p
  rw [boundary_two_terms hM x c (i + 1, 0, 0) (i + 1, 0, false) (i, ringPartner (x i) 0, true)
    (by simp) hsub] at h0
  rw [hstrip (i + 1) 0 false, hstrip i (ringPartner (x i) 0) true, mul_assoc, mul_assoc,
    mul_comm (c (tkFaceCell hM x (i + 1, 0, false))),
    mul_comm (c (tkFaceCell hM x (i, 0, false))),
    ← mul_assoc, ← mul_assoc, tkBoundary_ring_pos hM x (i + 1) 0,
    tkBoundary_ring_neg hM x i 0] at h0
  simp only [Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, mul_one, one_mul] at h0
  cases hx : x i <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at h0 ⊢ <;> linarith

/-- **Exact Betti numbers of the flat triangulated Torus (`x = 0`)**:
`β₂(T²) = 1` and `β₁(T²) = 2`. -/
theorem bettiNumber_one_torus {M : ℕ} (hM : 3 ≤ M) [NeZero M] :
    TauCeti.bettiNumber ℝ
        (AbstractSimplicialComplex.Realization (torusOrKlein M (fun _ => false))) 2 = 1 ∧
      TauCeti.bettiNumber ℝ
        (AbstractSimplicialComplex.Realization (torusOrKlein M (fun _ => false))) 1 = 2 := by
  let x : Fin M → Bool := fun _ => false
  let K := torusOrKlein M x
  have : Fintype (SimplexSet K 0) := Fintype.ofFinite _
  have : Fintype (SimplexSet K 1) := Fintype.ofEquiv _ (tkEdgeEquiv hM x)
  have : Fintype (SimplexSet K 2) := Fintype.ofEquiv _ (tkFaceEquiv hM x)
  let fund : TauCeti.OrderedSimplicialChain K ℝ 2 :=
    ∑ p : TKFaceIdx M, Finsupp.single (tkFaceCell hM x p) (stripSign false p.2.1 p.2.2)
  have hfund_apply : ∀ p : TKFaceIdx M,
      fund (tkFaceCell hM x p) = stripSign false p.2.1 p.2.2 := by
    intro p
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      have hne : tkFaceCell hM x q ≠ tkFaceCell hM x p :=
        fun h => hq ((tkFaceEquiv hM x).injective (by simpa only [tkFaceEquiv_apply] using h))
      exact Finsupp.single_eq_of_ne hne.symm
    · simp
  have hfund_ker : TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 1 fund = 0 := by
    ext e
    obtain ⟨⟨i, j, t⟩, rfl⟩ := (tkEdgeEquiv hM x).surjective e
    rw [tkEdgeEquiv_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl
    · have hsub : ∀ p : TKFaceIdx M, tkEdge x (i, j, 0) ⊆ tkFace x p ↔
          p = (i, j, false) ∨ p = (i - 1, ringPartner (x (i - 1)) j, true) :=
        fun p => tkEdge_subset_tkFace_iff hM x (i, j, 0) p
      rw [boundary_two_terms hM x fund (i, j, 0) (i, j, false)
        (i - 1, ringPartner (x (i - 1)) j, true) (by simp) hsub]
      rw [hfund_apply, hfund_apply]
      have h1 := tkBoundary_ring_pos hM x i j
      have h2 := tkBoundary_ring_neg hM x (i - 1) j
      rw [sub_add_cancel] at h2
      simp only [x, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      linarith
    · rw [boundary_two_terms hM x fund (i, j, 1) (i, j, false) (i, j - 1, true) (by simp)
        (fun p => tkEdge_subset_tkFace_iff hM x (i, j, 1) p)]
      rw [hfund_apply, hfund_apply]
      exact tkBoundary_vert hM x i j
    · rw [boundary_two_terms hM x fund (i, j, 2) (i, j, false) (i, j, true) (by simp)
        (fun p => tkEdge_subset_tkFace_iff hM x (i, j, 2) p)]
      rw [hfund_apply, hfund_apply]
      exact tkBoundary_diag hM x i j
  have hker_eq : LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 1) =
      Submodule.span ℝ {fund} := by
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hc
      obtain ⟨hstrip, hstep⟩ := two_cycle_propagation hM x hc
      have hall : ∀ n : ℕ, (hn : n < M) →
          c (tkFaceCell hM x (⟨n, hn⟩, 0, false)) = c (tkFaceCell hM x (0, 0, false)) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hk' : k < M := Nat.lt_of_succ_lt hk
          have hsucc : (⟨k + 1, hk⟩ : Fin M) = ⟨k, hk'⟩ + 1 := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
          rw [hsucc, hstep ⟨k, hk'⟩, ih hk']
          simp [x]
      refine ⟨c (tkFaceCell hM x (0, 0, false)), ?_⟩
      ext f
      obtain ⟨⟨i, j, b⟩, rfl⟩ := (tkFaceEquiv hM x).surjective f
      rw [tkFaceEquiv_apply, Finsupp.smul_apply, smul_eq_mul, hfund_apply, hstrip i j b,
        hall i.val i.isLt, mul_comm]
    · rintro ⟨a, rfl⟩
      rw [map_smul, hfund_ker, smul_zero]
  have hb2 : TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 2 = 1 := by
    rw [bettiNumber_two_eq_finrank_ker_boundary K (isEmpty_torusOrKlein_three hM x),
      hker_eq, finrank_span_singleton]
    intro h0
    have := congrArg (fun f : TauCeti.OrderedSimplicialChain K ℝ 2 =>
      f (tkFaceCell hM x (0, 0, false))) h0
    rw [hfund_apply] at this
    simp [stripSign] at this
  have hb0 := bettiNumber_zero_torusOrKlein hM x
  have heuler := euler_poincare_dim2 K (isEmpty_torusOrKlein_three hM x)
  obtain ⟨hc0, hc1, hc2, _⟩ := card_torusOrKlein_cells hM x
  rw [hb0, hb2, hc0, hc1, hc2] at heuler
  dsimp only [K, x] at heuler hb2
  push_cast at heuler
  exact ⟨hb2, by omega⟩

/-- **Exact Betti numbers of the flat triangulated Klein Bottle (`x = marked z`)**:
`β₂(K²) = 0` and `β₁(K²) = 1`. -/
theorem bettiNumber_one_klein {M : ℕ} (hM : 3 ≤ M) [NeZero M] (z : Fin M) :
    TauCeti.bettiNumber ℝ
        (AbstractSimplicialComplex.Realization
          (torusOrKlein M (Cslib.Quantum.marked z))) 2 = 0 ∧
      TauCeti.bettiNumber ℝ
        (AbstractSimplicialComplex.Realization
          (torusOrKlein M (Cslib.Quantum.marked z))) 1 = 1 := by
  let x : Fin M → Bool := Cslib.Quantum.marked z
  let K := torusOrKlein M x
  have : Fintype (SimplexSet K 0) := Fintype.ofFinite _
  have : Fintype (SimplexSet K 1) := Fintype.ofEquiv _ (tkEdgeEquiv hM x)
  have : Fintype (SimplexSet K 2) := Fintype.ofEquiv _ (tkFaceEquiv hM x)
  have hker_bot : LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 1) = ⊥ := by
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hc
      obtain ⟨hstrip, hstep⟩ := two_cycle_propagation hM x hc
      have hprefix : ∀ n : ℕ, (hn : n < M) →
          c (tkFaceCell hM x (⟨n, hn⟩, 0, false)) =
            (if z.val < n then -1 else 1) * c (tkFaceCell hM x (0, 0, false)) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk' : k < M := Nat.lt_of_succ_lt hk
          have hsucc : (⟨k + 1, hk⟩ : Fin M) = ⟨k, hk'⟩ + 1 := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
          rw [hsucc, hstep ⟨k, hk'⟩, ih hk']
          by_cases hkz : (⟨k, hk'⟩ : Fin M) = z
          · have hzv : z.val = k := congrArg Fin.val hkz.symm
            have hxk : x ⟨k, hk'⟩ = true := by simp [x, Cslib.Quantum.marked, hkz]
            simp only [hxk, ↓reduceIte, show ¬ z.val < k by omega, show z.val < k + 1 by omega]
            ring
          · have hzv : z.val ≠ k := fun h => hkz (Fin.ext h.symm)
            have hxk : x ⟨k, hk'⟩ = false := by simp [x, Cslib.Quantum.marked, hkz]
            simp only [hxk, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : z.val < k
            · simp only [hlt, ↓reduceIte, show z.val < k + 1 by omega]; ring
            · simp only [hlt, ↓reduceIte, show ¬ z.val < k + 1 by omega]; ring
      have hlast : (⟨M - 1, by omega⟩ : Fin M) + 1 = 0 := by
        ext
        have hMpos : 0 < M := by omega
        simp [Fin.val_add, Nat.sub_add_cancel hMpos]
      have hwrap := hstep ⟨M - 1, by omega⟩
      rw [hlast, hprefix (M - 1) (by omega)] at hwrap
      have hzero0 : c (tkFaceCell hM x (0, 0, false)) = 0 := by
        by_cases hzm : z.val = M - 1
        · have hz_eq : (⟨M - 1, by omega⟩ : Fin M) = z := Fin.ext hzm.symm
          have hxm : x ⟨M - 1, by omega⟩ = true := by simp [x, Cslib.Quantum.marked, hz_eq]
          simp only [hxm, ↓reduceIte, show ¬ z.val < M - 1 by omega] at hwrap
          linarith
        · have hz_ne : (⟨M - 1, by omega⟩ : Fin M) ≠ z := fun h => hzm (congrArg Fin.val h.symm)
          have hxm : x ⟨M - 1, by omega⟩ = false := by simp [x, Cslib.Quantum.marked, hz_ne]
          have hlt : z.val < M - 1 := by omega
          simp only [hxm, Bool.false_eq_true, ↓reduceIte, hlt] at hwrap
          linarith
      ext f
      obtain ⟨⟨i, j, b⟩, rfl⟩ := (tkFaceEquiv hM x).surjective f
      rw [tkFaceEquiv_apply, Finsupp.coe_zero, Pi.zero_apply, hstrip i j b, hprefix i.val i.isLt,
        hzero0]
      ring
    · rintro rfl; simp
  have hb2 : TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) 2 = 0 := by
    rw [bettiNumber_two_eq_finrank_ker_boundary K (isEmpty_torusOrKlein_three hM x),
      hker_bot, finrank_bot]
  have hb0 := bettiNumber_zero_torusOrKlein hM x
  have heuler := euler_poincare_dim2 K (isEmpty_torusOrKlein_three hM x)
  obtain ⟨hc0, hc1, hc2, _⟩ := card_torusOrKlein_cells hM x
  rw [hb0, hb2, hc0, hc1, hc2] at heuler
  dsimp only [K, x] at heuler hb2
  push_cast at heuler
  exact ⟨hb2, by omega⟩

end TorusKleinBettiComputation

end

end Papers.arxiv_2309_10800
