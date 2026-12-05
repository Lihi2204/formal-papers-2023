module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.ForestPathPartition
public import Papers.arxiv_2308_10600.PolylineExtension

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feedback Edge Number Kernelization (Repaired Lemma 3 and Theorem 2)

Formalizes the feedback-edge kernelization of Section 4 (`main.tex:382-563`) of arXiv:2308.10600:

* **Repaired Lemma 3 cumulative cutoff (`fenShortEdgeSum`, `fenCutoff`, `fenShortEdgeSum_le`)**:
  replaces `p_i > 9 * ℓ * p_{i-1}` with the cumulative threshold `p_i ≥ 12 * S_{i-1} + 6 * ℓ + 2`,
  guaranteeing `S_{i_0} ≤ |F'| * 37^ℓ` and sufficient subdivision vertices for simultaneous
  multi-path RAC extension (`exists_multi_rac_polyline_extension`).
* **Theorem 2 (`thm:fenkernel`, `main.tex:500`, `fenKernelVerts_spec`, `exists_fen_kernel`)**:
  every finite graph `G` admits an equivalent induced-subgraph kernel `G_short` of total size
  `|V(G_short)| + |E(G_short)| ≤ (36 * feedbackEdgeNum G) ^ (4 * feedbackEdgeNum G)`.

## Main definitions

* `fenShortEdgeSum`, `fenCutoff`: cumulative short-edge count and gap cutoff index `i₀`.
* `fenShortVerts`, `fenKernelVerts`: vertex sets of `G_short` inside the 2-core and in `G`.

## Main results

* `fenShortEdgeSum_le`, `fen_kernel_size_arith`: repaired Lemma 3 and Theorem 2 arithmetic bounds.
* `hasBRACDrawing_of_fenShort`: multi-path RAC extension from `G_short` to the 2-core `G'`.
* `fenKernelVerts_spec`, `exists_fen_kernel`: Theorem 2 (`thm:fenkernel`, `main.tex:500`).
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal
open scoped BigOperators

/-! ### 2. Repaired Lemma 3 Cutoff and Exact Theorem 2 Arithmetic Bound -/

/-- Cumulative edge count `S_i = p_0 + ∑_{j < i} p_j` of `G_short` when keeping the first `i`
paths of a sorted path partition. -/
def fenShortEdgeSum {ℓ : ℕ} (p0 : ℕ) (p : Fin ℓ → ℕ) (i : ℕ) : ℕ :=
  p0 + ∑ j : Fin ℓ, if j.val < i then p j else 0

/-- Base value `fenShortEdgeSum p0 p 0 = p0`. -/
theorem fenShortEdgeSum_zero {ℓ : ℕ} (p0 : ℕ) (p : Fin ℓ → ℕ) :
    fenShortEdgeSum p0 p 0 = p0 := by
  simp [fenShortEdgeSum]

/-- Step recurrence for `fenShortEdgeSum`. -/
theorem fenShortEdgeSum_succ {ℓ : ℕ} (p0 : ℕ) (p : Fin ℓ → ℕ) {i : ℕ} (hi : i < ℓ) :
    fenShortEdgeSum p0 p (i + 1) = fenShortEdgeSum p0 p i + p ⟨i, hi⟩ := by
  unfold fenShortEdgeSum
  have hsum : (∑ j : Fin ℓ, if j.val < i + 1 then p j else 0) =
      (∑ j : Fin ℓ, if j.val < i then p j else 0) + p ⟨i, hi⟩ := by
    have hsplit : ∀ j : Fin ℓ, (if j.val < i + 1 then p j else 0) =
        (if j.val < i then p j else 0) + (if j = ⟨i, hi⟩ then p j else 0) := by
      intro j
      by_cases hji : j = ⟨i, hi⟩
      · subst hji; simp
      · have hne : j.val ≠ i := fun h => hji (Fin.ext h)
        by_cases hlt : j.val < i
        · simp [hji, hlt, Nat.lt_succ_of_lt hlt]
        · have hnl : ¬ j.val < i + 1 := by omega
          simp [hji, hlt, hnl]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

/-- Repaired cumulative cutoff index `i₀ ≤ ℓ`: the smallest `i ≤ ℓ` such that either `i = ℓ` or
`p i ≥ 12 * S_i + 6 * ℓ + 2`. -/
noncomputable def fenCutoff {ℓ : ℕ} (p0 : ℕ) (p : Fin ℓ → ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ i, i = ℓ ∨
    ∃ h : i < ℓ, 12 * fenShortEdgeSum p0 p i + 6 * ℓ + 2 ≤ p ⟨i, h⟩ from ⟨ℓ, Or.inl rfl⟩)

/-- `fenCutoff p0 p ≤ ℓ`. -/
theorem fenCutoff_le {ℓ : ℕ} (p0 : ℕ) (p : Fin ℓ → ℕ) : fenCutoff p0 p ≤ ℓ := by
  classical
  exact Nat.find_min' _ (Or.inl rfl)

/-- Specification of `fenCutoff`: either `fenCutoff p0 p = ℓ`, or it satisfies the gap threshold. -/
theorem fenCutoff_spec {ℓ : ℕ} (p0 : ℕ) (p : Fin ℓ → ℕ) :
    fenCutoff p0 p = ℓ ∨
      ∃ h : fenCutoff p0 p < ℓ,
        12 * fenShortEdgeSum p0 p (fenCutoff p0 p) + 6 * ℓ + 2 ≤ p ⟨fenCutoff p0 p, h⟩ := by
  classical
  exact Nat.find_spec (show ∃ i, i = ℓ ∨
    ∃ h : i < ℓ, 12 * fenShortEdgeSum p0 p i + 6 * ℓ + 2 ≤ p ⟨i, h⟩ from ⟨ℓ, Or.inl rfl⟩)

/-- Minimality of `fenCutoff`: every index strictly below `fenCutoff p0 p` is strictly below the
gap threshold. -/
theorem fenCutoff_lt_of_lt {ℓ : ℕ} (p0 : ℕ) (p : Fin ℓ → ℕ) {k : ℕ}
    (hk : k < fenCutoff p0 p) (hkl : k < ℓ) :
    p ⟨k, hkl⟩ < 12 * fenShortEdgeSum p0 p k + 6 * ℓ + 2 := by
  classical
  have hmin := Nat.find_min (show ∃ i, i = ℓ ∨
    ∃ h : i < ℓ, 12 * fenShortEdgeSum p0 p i + 6 * ℓ + 2 ≤ p ⟨i, h⟩ from ⟨ℓ, Or.inl rfl⟩) hk
  push Not at hmin
  exact hmin.2 hkl

/-- Every long path (`fenCutoff p0 p ≤ j.val`) satisfies the repaired Lemma 3 length bound
`12 * S_{i₀} + 6 * ℓ + 2 ≤ p j`. -/
theorem fenCutoff_long_ge {ℓ : ℕ} (p0 : ℕ) {p : Fin ℓ → ℕ} (hmono : Monotone p)
    {j : Fin ℓ} (hj : fenCutoff p0 p ≤ j.val) :
    12 * fenShortEdgeSum p0 p (fenCutoff p0 p) + 6 * ℓ + 2 ≤ p j := by
  classical
  have hspec := Nat.find_spec (show ∃ i, i = ℓ ∨
    ∃ h : i < ℓ, 12 * fenShortEdgeSum p0 p i + 6 * ℓ + 2 ≤ p ⟨i, h⟩ from ⟨ℓ, Or.inl rfl⟩)
  change fenCutoff p0 p = ℓ ∨
    ∃ h : fenCutoff p0 p < ℓ, 12 * fenShortEdgeSum p0 p (fenCutoff p0 p) + 6 * ℓ + 2 ≤
      p ⟨fenCutoff p0 p, h⟩ at hspec
  rcases hspec with heq | ⟨hlt, hge⟩
  · omega
  · exact hge.trans (hmono (show (⟨fenCutoff p0 p, hlt⟩ : Fin ℓ) ≤ j from hj))

/-- **Repaired Lemma 3 growth bound**: whenever `1 ≤ p0` and `ℓ ≤ 4 * p0 - 3`, the total edge count
of `G_short` satisfies `fenShortEdgeSum p0 p (fenCutoff p0 p) ≤ p0 * 37 ^ ℓ`. -/
theorem fenShortEdgeSum_le {ℓ : ℕ} {p0 : ℕ} (hp0 : 1 ≤ p0) (hℓ : ℓ ≤ 4 * p0 - 3)
    (p : Fin ℓ → ℕ) :
    fenShortEdgeSum p0 p (fenCutoff p0 p) ≤ p0 * 37 ^ ℓ := by
  classical
  have hrec : ∀ i ≤ fenCutoff p0 p, fenShortEdgeSum p0 p i ≤ p0 * 37 ^ i := by
    intro i hi
    induction i with
    | zero => simp [fenShortEdgeSum]
    | succ i ih =>
      have hlt_cut : i < fenCutoff p0 p := by omega
      have hlt_l : i < ℓ := lt_of_lt_of_le hlt_cut (fenCutoff_le p0 p)
      have hmin := Nat.find_min (show ∃ k, k = ℓ ∨
        ∃ h : k < ℓ, 12 * fenShortEdgeSum p0 p k + 6 * ℓ + 2 ≤ p ⟨k, h⟩ from ⟨ℓ, Or.inl rfl⟩)
        hlt_cut
      push Not at hmin
      have hp_lt : p ⟨i, hlt_l⟩ < 12 * fenShortEdgeSum p0 p i + 6 * ℓ + 2 := hmin.2 hlt_l
      have hSi_ge : p0 ≤ fenShortEdgeSum p0 p i := by simp [fenShortEdgeSum]
      have hstep : fenShortEdgeSum p0 p (i + 1) ≤ 37 * fenShortEdgeSum p0 p i := by
        rw [fenShortEdgeSum_succ p0 p hlt_l]; omega
      have hih := ih (by omega)
      calc fenShortEdgeSum p0 p (i + 1)
          ≤ 37 * fenShortEdgeSum p0 p i := hstep
        _ ≤ 37 * (p0 * 37 ^ i) := Nat.mul_le_mul_left 37 hih
        _ = p0 * 37 ^ (i + 1) := by ring
  calc fenShortEdgeSum p0 p (fenCutoff p0 p)
      ≤ p0 * 37 ^ fenCutoff p0 p := hrec _ le_rfl
    _ ≤ p0 * 37 ^ ℓ :=
        Nat.mul_le_mul_left p0 (Nat.pow_le_pow_right (by norm_num) (fenCutoff_le p0 p))

/-- Exact Theorem 2 arithmetic inequality: for `1 ≤ k`, `ℓ ≤ 4 * k - 3`, and `S ≤ k * 37 ^ ℓ`,
`2 * S + 4 * k ≤ (36 * k) ^ (4 * k)`. -/
theorem fen_kernel_size_arith {k ℓ S : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ 4 * k - 3)
    (hS : S ≤ k * 37 ^ ℓ) :
    2 * S + 4 * k ≤ (36 * k) ^ (4 * k) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hℓ1 : ℓ ≤ 1 := by omega
    have h37 : 37 ^ ℓ ≤ 37 ^ 1 := Nat.pow_le_pow_right (by norm_num) hℓ1
    have hS1 : S ≤ 37 := by nlinarith
    calc 2 * S + 4 * 1 ≤ 2 * 37 + 4 := by omega
      _ ≤ (36 * 1) ^ (4 * 1) := by norm_num
  · have hk2 : 2 ≤ k := by omega
    have h1 : 1 ≤ 37 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
    have h6 : 2 * S + 4 * k ≤ 6 * k * 37 ^ ℓ := by nlinarith
    have hpow1 : 37 ^ ℓ ≤ (36 * k) ^ (4 * k - 3) := by
      calc 37 ^ ℓ ≤ 37 ^ (4 * k - 3) := Nat.pow_le_pow_right (by norm_num) hℓ
        _ ≤ (36 * k) ^ (4 * k - 3) := Nat.pow_le_pow_left (by omega) _
    have hpow2 : 6 * k ≤ (36 * k) ^ 3 := by
      have h1k : 1 ≤ k * k := by nlinarith
      have : (36 * k) ^ 3 = 46656 * k * (k * k) := by ring
      nlinarith
    calc 2 * S + 4 * k
        ≤ 6 * k * 37 ^ ℓ := h6
      _ ≤ (36 * k) ^ 3 * (36 * k) ^ (4 * k - 3) := Nat.mul_le_mul hpow2 hpow1
      _ = (36 * k) ^ (3 + (4 * k - 3)) := (pow_add _ _ _).symm
      _ = (36 * k) ^ (4 * k) := by congr 1; omega

/-! ### 3. Short-Path Subgraph and Multi-Path RAC Extension -/

/-- Vertex set of `G_short` inside a 2-core graph `G'` given a sorted path decomposition `D` and
cutoff index `i₀`: all special vertices plus all interior vertices of short paths `i < i₀`. -/
noncomputable def fenShortVerts {V' : Type*} [Fintype V'] {T : SimpleGraph V'} {S : Finset V'}
    (D : ForestPathDecomp T S) (i₀ : ℕ) : Finset V' := by
  classical
  exact S ∪ Finset.univ.filter fun v =>
    ∃ (i : Fin D.numPaths), i.val < i₀ ∧
      ∃ (k : Fin (D.len i + 1)), 0 < k.val ∧ k.val < D.len i ∧ D.verts i k = v

/-- Membership characterization for `fenShortVerts`. -/
theorem mem_fenShortVerts_iff {V' : Type*} [Fintype V'] {T : SimpleGraph V'} {S : Finset V'}
    (D : ForestPathDecomp T S) (i₀ : ℕ) (v : V') :
    v ∈ fenShortVerts D i₀ ↔ v ∈ S ∨
      ∃ (i : Fin D.numPaths), i.val < i₀ ∧
        ∃ (k : Fin (D.len i + 1)), 0 < k.val ∧ k.val < D.len i ∧ D.verts i k = v := by
  classical
  unfold fenShortVerts
  simp [Finset.mem_union, Finset.mem_filter]

/-- Upper bound on the number of vertices in `fenShortVerts D i₀`. -/
theorem card_fenShortVerts_le {V' : Type*} [Fintype V'] {T : SimpleGraph V'} {S : Finset V'}
    (D : ForestPathDecomp T S) (p0 i₀ : ℕ) :
    (fenShortVerts D i₀).card ≤ S.card + fenShortEdgeSum p0 D.len i₀ := by
  classical
  let intr : Finset V' := Finset.univ.filter fun v =>
    ∃ (i : Fin D.numPaths), i.val < i₀ ∧
      ∃ (k : Fin (D.len i + 1)), 0 < k.val ∧ k.val < D.len i ∧ D.verts i k = v
  have hunion : (fenShortVerts D i₀).card ≤ S.card + intr.card :=
    Finset.card_union_le S intr
  let pairs : Finset ((i : Fin D.numPaths) × Fin (D.len i)) :=
    Finset.univ.filter fun q => q.1.val < i₀
  have hint_le : intr.card ≤ pairs.card := by
    let f : V' → Option ((i : Fin D.numPaths) × Fin (D.len i)) := fun v =>
      if h : ∃ (i : Fin D.numPaths), i.val < i₀ ∧
          ∃ (k : Fin (D.len i + 1)), 0 < k.val ∧ k.val < D.len i ∧ D.verts i k = v then
        let i := Classical.choose h
        let hk := Classical.choose (Classical.choose_spec h).2
        some ⟨i, ⟨hk.val, (Classical.choose_spec (Classical.choose_spec h).2).2.1⟩⟩
      else none
    have hcard_le : intr.card ≤ (pairs.image fun q => D.verts q.1 q.2.castSucc).card := by
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨i, hi, k, hk0, hkl, rfl⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨⟨i, ⟨k.val, hkl⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        rfl⟩
    exact hcard_le.trans Finset.card_image_le
  have hpairs_eq : pairs.card = ∑ j : Fin D.numPaths, if j.val < i₀ then D.len j else 0 := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < i₀ <;> simp [hj]
  unfold fenShortEdgeSum
  omega

/-- Every edge of `G'.induce (fenShortVerts D i₀)` either lies in `F'` or belongs to a short path
`i < i₀`, yielding `edgeFinset.card ≤ fenShortEdgeSum F'.card D.len i₀`. -/
theorem card_edgeFinset_fenShort_le {V' : Type*} [Fintype V']
    {G' : SimpleGraph V'} {F' : Finset (Sym2 V')}
    {S : Finset V'} (D : ForestPathDecomp (G'.deleteEdges (F' : Set (Sym2 V'))) S)
    (hmono : Monotone D.len) (hp0 : 1 ≤ F'.card) :
    let _ : DecidableRel G'.Adj := Classical.decRel _
    ((G'.induce (fenShortVerts D (fenCutoff F'.card D.len) : Set V')).edgeFinset).card ≤
      fenShortEdgeSum F'.card D.len (fenCutoff F'.card D.len) := by
  classical
  set i₀ := fenCutoff F'.card D.len
  set V_s := fenShortVerts D i₀
  let G_s := G'.induce (V_s : Set V')
  -- Every long path has length ≥ 14 ≥ 2, so every edge of a long path has an interior endpoint ∉
  -- V_s.
  have hlong_not_Vs : ∀ (i : Fin D.numPaths) (k : Fin (D.len i)), i₀ ≤ i.val →
      D.verts i k.castSucc ∉ V_s ∨ D.verts i k.succ ∉ V_s := by
    intro i k hi
    have hlen : 2 ≤ D.len i := by
      have hge := fenCutoff_long_ge F'.card hmono hi
      have hS0 : 1 ≤ fenShortEdgeSum F'.card D.len i₀ := by unfold fenShortEdgeSum; omega
      omega
    have hnot_in : ∀ (r : Fin (D.len i + 1)), 0 < r.val → r.val < D.len i → D.verts i r ∉ V_s := by
      intro r hr0 hrl hmem
      rcases (mem_fenShortVerts_iff D i₀ _).mp hmem with hS | ⟨i', hi', k', hk'0, hk'l, heq⟩
      · exact D.interior_not_mem i r hr0 hrl hS
      · have := (D.interior_inj i' i k' r hk'0 hk'l hr0 hrl heq).1
        subst this; omega
    by_cases hk0 : k.val = 0
    · right; exact hnot_in k.succ (by simp) (by simp [Fin.val_succ, hk0]; omega)
    · left; exact hnot_in k.castSucc (by simp; omega) k.isLt
  let shortEdges : Finset (Sym2 V') :=
    F' ∪ ((Finset.univ.filter fun q : (i : Fin D.numPaths) × Fin (D.len i) => q.1.val < i₀).image
      fun q => s(D.verts q.1 q.2.castSucc, D.verts q.1 q.2.succ))
  have hmap_sub : G_s.edgeFinset.image (Sym2.map Subtype.val) ⊆ shortEdges := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ u v =>
      have hadj : G'.Adj u.1 v.1 := SimpleGraph.mem_edgeFinset.mp he'
      by_cases hmemF : s(u.1, v.1) ∈ F'
      · exact Finset.mem_union_left _ hmemF
      · have hTadj : s(u.1, v.1) ∈ (G'.deleteEdges (F' : Set (Sym2 V'))).edgeSet :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hmemF⟩
        obtain ⟨i, k, hik⟩ := D.edge_surj _ hTadj
        have hi_lt : i.val < i₀ := by
          by_contra hge; push Not at hge
          rcases hlong_not_Vs i k hge with h1 | h2 <;>
          · rcases Sym2.eq_iff.mp hik with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · first | exact h1 (ha.symm ▸ u.2) | exact h2 (hb.symm ▸ v.2)
            · first | exact h1 (ha.symm ▸ v.2) | exact h2 (hb.symm ▸ u.2)
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, k⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, hik⟩)
  have hcard_inj : (G_s.edgeFinset.image (Sym2.map Subtype.val)).card = G_s.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hpairs_card :
      (Finset.univ.filter fun q : (i : Fin D.numPaths) × Fin (D.len i) => q.1.val < i₀).card =
        ∑ j : Fin D.numPaths, if j.val < i₀ then D.len j else 0 := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < i₀ <;> simp [hj]
  calc G_s.edgeFinset.card
      = (G_s.edgeFinset.image (Sym2.map Subtype.val)).card := hcard_inj.symm
    _ ≤ shortEdges.card := Finset.card_le_card hmap_sub
    _ ≤ F'.card + ((Finset.univ.filter fun q : (i : Fin D.numPaths) × Fin (D.len i) =>
          q.1.val < i₀).image fun q => s(D.verts q.1 q.2.castSucc, D.verts q.1 q.2.succ)).card :=
        Finset.card_union_le _ _
    _ ≤ F'.card + (Finset.univ.filter fun q : (i : Fin D.numPaths) × Fin (D.len i) =>
          q.1.val < i₀).card := Nat.add_le_add_left Finset.card_image_le _
    _ = fenShortEdgeSum F'.card D.len i₀ := by rw [hpairs_card]; rfl

/-- **Multi-path extension of a RAC drawing of `G_short` to the 2-core graph `G'`**
(`main.tex:540-549`). Every `b`-bend `β`-restricted RAC drawing of `G'.induce (fenShortVerts D i₀)`
extends with `0` additional bends to a `b`-bend `β`-restricted RAC drawing of `G'`. -/
theorem hasBRACDrawing_of_fenShort {V' : Type*} [Fintype V']
    {G' : SimpleGraph V'} {F' : Finset (Sym2 V')}
    (hne : F'.Nonempty)
    {S : Finset V'} (hfS : ∀ e ∈ F', ∀ v ∈ e, v ∈ S)
    (D : ForestPathDecomp (G'.deleteEdges (F' : Set (Sym2 V'))) S)
    (hmono : Monotone D.len) {b : ℕ} {β : Sym2 V' → Fin 4}
    (hshort : HasBRACDrawing
      (G'.induce (fenShortVerts D (fenCutoff F'.card D.len) : Set V')) b
      (fun e => β (Sym2.map Subtype.val e))) :
    HasBRACDrawing G' b β := by
  classical
  set i₀ := fenCutoff F'.card D.len
  set V_s := fenShortVerts D i₀
  let G_s := G'.induce (V_s : Set V')
  obtain ⟨Ds, hDs⟩ := (hasBRACDrawing_iff G_s b _).mp hshort
  have hp0 : 1 ≤ F'.card := Finset.card_pos.mpr hne
  have hi0_le : i₀ ≤ D.numPaths := fenCutoff_le F'.card D.len
  set t := D.numPaths - i₀
  let longIdx : Fin t → Fin D.numPaths := fun j => ⟨i₀ + j.val, by omega⟩
  -- Build `V₀` (vertices of `Ds`) and `S₀` (one oriented copy of every straight segment of `Ds`).
  let V₀ : Finset ℂ := Finset.univ.image Ds.vertex
  let edgeSegs : Sym2 (V_s : Set V') → Finset (ℂ × ℂ) := fun e =>
    if he : e ∈ G_s.edgeSet then
      let p := Quot.out e
      have hadj : G_s.Adj p.1 p.2 := by
        have hq : s(p.1, p.2) = e := Quot.out_eq e
        rw [← hq] at he; exact he
      (Finset.univ : Finset (Fin (Ds.route hadj).segments)).image fun k =>
        ((Ds.route hadj).point k.castSucc, (Ds.route hadj).point k.succ)
    else ∅
  let S₀ : Finset (ℂ × ℂ) := G_s.edgeFinset.biUnion edgeSegs
  have hS₀_card : S₀.card ≤ 4 * G_s.edgeFinset.card := by
    calc S₀.card
        ≤ ∑ e ∈ G_s.edgeFinset, (edgeSegs e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ G_s.edgeFinset, 4 := Finset.sum_le_sum fun e he => by
          have he' : e ∈ G_s.edgeSet := SimpleGraph.mem_edgeFinset.mp he
          simp only [edgeSegs, he', ↓reduceDIte]
          have hle := hDs.edge_le (u := (Quot.out e).1) (v := (Quot.out e).2)
            (by have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
                rw [← hq] at he'; exact he')
          have hb3 : (Ds.route (u := (Quot.out e).1) (v := (Quot.out e).2) _).bends ≤ 3 :=
            hle.trans (Nat.lt_succ_iff.mp (β _).isLt)
          exact Finset.card_image_le.trans (by simp [Route.segments]; omega)
      _ = 4 * G_s.edgeFinset.card := by simp [mul_comm]
  have hS₀_mem : ∀ seg ∈ S₀, ∃ (u v : (V_s : Set V')) (h : G_s.Adj u v)
      (k : Fin (Ds.route h).segments),
      s(u, v) ∈ G_s.edgeSet ∧ Quot.out (s(u, v)) = (u, v) ∧
      seg = ((Ds.route h).point k.castSucc, (Ds.route h).point k.succ) := by
    intro seg hseg
    obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hseg
    have he' : e ∈ G_s.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    simp only [edgeSegs, he', ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨k, rfl⟩ := hmem
    have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    have hadj : G_s.Adj (Quot.out e).1 (Quot.out e).2 := by rw [← hq] at he'; exact he'
    refine ⟨(Quot.out e).1, (Quot.out e).2, hadj, k, hadj, ?_, rfl⟩
    rw [hq]
  have hS₀_ne : ∀ seg ∈ S₀, seg.1 ≠ seg.2 := by
    intro seg hseg
    obtain ⟨u, v, h, k, _, _, rfl⟩ := hS₀_mem seg hseg
    have hsf : (Ds.route h).start ≠ (Ds.route h).finish := by
      rw [Ds.route_start h, Ds.route_finish h]
      exact fun heq => h.ne (Ds.vertex_injective heq)
    intro heq
    have hev : (Ds.route h).eval k 0 = (Ds.route h).eval k 1 := by
      simpa [Route.eval] using heq
    rcases Ds.route_simple h k k 0 1 (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) hev with hpos | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [Route.position] at hpos; linarith
    · apply hsf
      have ha := (Ds.route h).at_eq_start k (Set.left_mem_Icc.mpr zero_le_one) h0
      have hb := (Ds.route h).at_eq_finish k (Set.right_mem_Icc.mpr zero_le_one) h1
      exact ha.symm.trans (hev.trans hb)
    · have hk_lt : (k.val : ℝ) < ((Ds.route h).bends : ℝ) + 1 := by
        exact_mod_cast (show k.val < (Ds.route h).bends + 1 from k.isLt)
      simp [Route.AtEnd, Route.position, Route.segments] at h0
      linarith
  have hS₀_nonpar : ∀ seg₁ ∈ S₀, ∀ seg₂ ∈ S₀, seg₁ ≠ seg₂ →
      ∀ z : ℂ, OnOpenSeg seg₁.1 seg₁.2 z → OnOpenSeg seg₂.1 seg₂.2 z →
        cross2 (seg₁.2 - seg₁.1) (seg₂.2 - seg₂.1) ≠ 0 := by
    intro seg₁ h1 seg₂ h2 hne z hz1 hz2
    obtain ⟨u₁, v₁, hadj1, k₁, _, hq1, rfl⟩ := hS₀_mem seg₁ h1
    obtain ⟨u₂, v₂, hadj2, k₂, _, hq2, rfl⟩ := hS₀_mem seg₂ h2
    obtain ⟨s, hs, hzs⟩ := (onOpenSeg_iff _ _ _).mp hz1
    obtain ⟨w, hw, hzw⟩ := (onOpenSeg_iff _ _ _).mp hz2
    have hev1 : (Ds.route hadj1).eval k₁ s = z := by
      rw [Route.eval, ← segPt_eq_lineMap]; exact hzs
    have hev2 : (Ds.route hadj2).eval k₂ w = z := by
      rw [Route.eval, ← segPt_eq_lineMap]; exact hzw
    have hk1_le : (k₁.val : ℝ) + 1 ≤ ((Ds.route hadj1).bends : ℝ) + 1 := by
      exact_mod_cast (show k₁.val + 1 ≤ (Ds.route hadj1).bends + 1 from k₁.isLt)
    have hk2_le : (k₂.val : ℝ) + 1 ≤ ((Ds.route hadj2).bends : ℝ) + 1 := by
      exact_mod_cast (show k₂.val + 1 ≤ (Ds.route hadj2).bends + 1 from k₂.isLt)
    have hk1_nn : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
    have hk2_nn : (0 : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_nonneg _
    have hint1 : (Ds.route hadj1).eval k₁ s ∈ routeInterior (Ds.route hadj1) :=
      (mem_routeInterior_iff _ _).mpr ⟨k₁, s, ⟨hs.1.le, hs.2.le⟩,
        fun h0 => by
          simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte] at h0
          linarith [hs.1, hk1_nn],
        fun h1' => by
          simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte, Nat.cast_add,
            Nat.cast_one] at h1'
          linarith [hs.2, hk1_le], rfl⟩
    have hint2 : (Ds.route hadj2).eval k₂ w ∈ routeInterior (Ds.route hadj2) :=
      (mem_routeInterior_iff _ _).mpr ⟨k₂, w, ⟨hw.1.le, hw.2.le⟩,
        fun h0 => by
          simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte] at h0
          linarith [hw.1, hk2_nn],
        fun h1' => by
          simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte, Nat.cast_add,
            Nat.cast_one] at h1'
          linarith [hw.2, hk2_le], rfl⟩
    by_cases hsame : s(u₁, v₁) = s(u₂, v₂)
    · exfalso
      have hp_eq : (u₁, v₁) = (u₂, v₂) := hq1.symm.trans ((congrArg Quot.out hsame).trans hq2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
      rcases Ds.route_simple hadj1 k₁ k₂ s w ⟨hs.1.le, hs.2.le⟩ ⟨hw.1.le, hw.2.le⟩
        (hev1.trans hev2.symm) with hpos | ⟨h0, _⟩ | ⟨h0, _⟩
      · simp only [Route.position] at hpos
        have hk_eq : k₁ = k₂ := by
          apply Fin.ext
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have : (k₁.val : ℝ) + 1 ≤ k₂.val := by exact_mod_cast hlt
            linarith [hs.2, hw.1]
          · have : (k₂.val : ℝ) + 1 ≤ k₁.val := by exact_mod_cast hgt
            linarith [hw.2, hs.1]
        subst hk_eq; exact hne rfl
      · simp [Route.AtEnd, Route.position] at h0; linarith [hs.1]
      · simp [Route.AtEnd, Route.position, Route.segments] at h0; linarith [hs.2]
    · have horth := ((Ds.isRAC_iff.mp hDs.rac) hadj1 hadj2 hsame k₁ k₂ s w
        ⟨hs.1.le, hs.2.le⟩ ⟨hw.1.le, hw.2.le⟩ (hev1.trans hev2.symm) hint1 hint2).2.2
      rw [segVec_eq, segVec_eq, orthogonal_iff] at horth
      have hv1 : (Ds.route hadj1).point k₁.succ - (Ds.route hadj1).point k₁.castSucc ≠ 0 :=
        sub_ne_zero.mpr (hS₀_ne _ h1).symm
      have hv2 : (Ds.route hadj2).point k₂.succ - (Ds.route hadj2).point k₂.castSucc ≠ 0 :=
        sub_ne_zero.mpr (hS₀_ne _ h2).symm
      intro hcr
      have hsq : dot2 ((Ds.route hadj1).point k₁.succ - (Ds.route hadj1).point k₁.castSucc)
            ((Ds.route hadj2).point k₂.succ - (Ds.route hadj2).point k₂.castSucc) ^ 2 +
          cross2 ((Ds.route hadj1).point k₁.succ - (Ds.route hadj1).point k₁.castSucc)
            ((Ds.route hadj2).point k₂.succ - (Ds.route hadj2).point k₂.castSucc) ^ 2 =
          ‖(Ds.route hadj1).point k₁.succ - (Ds.route hadj1).point k₁.castSucc‖ ^ 2 *
          ‖(Ds.route hadj2).point k₂.succ - (Ds.route hadj2).point k₂.castSucc‖ ^ 2 := by
        rw [dot2_eq, cross2_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        ring
      rw [horth, hcr] at hsq
      have hpos : 0 < ‖(Ds.route hadj1).point k₁.succ - (Ds.route hadj1).point k₁.castSucc‖ ^ 2 *
          ‖(Ds.route hadj2).point k₂.succ - (Ds.route hadj2).point k₂.castSucc‖ ^ 2 :=
        mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hv1)) (sq_pos_of_pos (norm_pos_iff.mpr hv2))
      linarith
  let ends : Fin t → ℂ × ℂ := fun j =>
    (Ds.vertex ⟨D.verts (longIdx j) 0, (mem_fenShortVerts_iff D i₀ _).mpr (Or.inl (D.start_mem _))⟩,
     Ds.vertex ⟨D.verts (longIdx j) (Fin.last _),
       (mem_fenShortVerts_iff D i₀ _).mpr (Or.inl (D.end_mem _))⟩)
  have hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀ := fun j =>
    ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
     Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hends_ne : ∀ j, (ends j).1 ≠ (ends j).2 := fun j h =>
    D.start_ne_end (longIdx j) (congrArg Subtype.val (Ds.vertex_injective h))
  let p : Fin t → ℕ := fun j => D.len (longIdx j)
  have hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j := fun j => by
    have hge : 12 * fenShortEdgeSum F'.card D.len i₀ + 6 * D.numPaths + 2 ≤ p j :=
      fenCutoff_long_ge F'.card hmono (j := longIdx j) (show i₀ ≤ (longIdx j).val by
        simp [longIdx])
    have he_le : G_s.edgeFinset.card ≤ fenShortEdgeSum F'.card D.len i₀ := by
      have h1 := card_edgeFinset_fenShort_le D hmono hp0
      convert h1 using 1
    have ht_le : t ≤ D.numPaths := by omega
    omega
  obtain ⟨pts, hpts_ends, hpts_notV₀, hpts_inj, hpts_seg_ne, hpts_notS₀, hpts_noV₀,
    hpts_old, hpts_new⟩ :=
    exists_multi_rac_polyline_extension V₀ S₀ hS₀_ne hS₀_nonpar ends hends_mem hends_ne p hp
  -- Helper classifying every vertex `v : V'` as either in `V_s` or a unique interior `(j, k)`.
  have hlong_vert_iff : ∀ v : V', v ∉ V_s ↔
      ∃ (j : Fin t) (k : Fin (p j + 1)), 0 < k.val ∧ k.val < p j ∧ D.verts (longIdx j) k = v := by
    intro v
    constructor
    · intro hv
      have hvS : v ∉ S := fun h => hv ((mem_fenShortVerts_iff D i₀ _).mpr (Or.inl h))
      obtain ⟨i, k, hk0, hkl, rfl⟩ := D.interior_surj v hvS
      have hi_ge : i₀ ≤ i.val := by
        by_contra hlt; push Not at hlt
        exact hv ((mem_fenShortVerts_iff D i₀ _).mpr (Or.inr ⟨i, hlt, k, hk0, hkl, rfl⟩))
      let j : Fin t := ⟨i.val - i₀, by omega⟩
      have hlj : longIdx j = i := Fin.ext (by simp [longIdx, j]; omega)
      refine ⟨j, Fin.cast (by dsimp only [p]; rw [hlj]) k, by simpa using hk0,
        by simpa [p, hlj] using hkl, ?_⟩
      have hcast : ∀ (i₁ i₂ : Fin D.numPaths) (he : i₁ = i₂) (r : Fin (D.len i₂ + 1)),
          D.verts i₁ (Fin.cast (by rw [he]) r) = D.verts i₂ r := by
        intro i₁ i₂ he r; subst he; rfl
      exact hcast (longIdx j) i hlj k
    · rintro ⟨j, k, hk0, hkl, rfl⟩ hmem
      rcases (mem_fenShortVerts_iff D i₀ _).mp hmem with hS | ⟨i', hi', k', hk'0, hk'l, heq⟩
      · exact D.interior_not_mem (longIdx j) k hk0 hkl hS
      · have := (D.interior_inj i' (longIdx j) k' k hk'0 hk'l hk0 hkl heq).1
        have : i'.val = i₀ + j.val := congrArg Fin.val this
        omega
  -- Define vertex embedding `vert : V' → ℂ`
  let vert : V' → ℂ := fun v =>
    if hv : v ∈ V_s then Ds.vertex ⟨v, hv⟩
    else
      let hex := (hlong_vert_iff v).mp hv
      let j := Classical.choose hex
      let k := Classical.choose (Classical.choose_spec hex)
      pts j k
  have hvert_long : ∀ (j : Fin t) (k : Fin (p j + 1)), vert (D.verts (longIdx j) k) = pts j k := by
    intro j k
    by_cases hk0 : k.val = 0
    · have hk' : k = (0 : Fin (p j + 1)) := Fin.ext hk0
      rw [hk']
      have hmem : D.verts (longIdx j) 0 ∈ V_s :=
        (mem_fenShortVerts_iff D i₀ _).mpr (Or.inl (D.start_mem _))
      simp only [vert, hmem, ↓reduceDIte]
      exact (hpts_ends j).1.symm
    · by_cases hkl : k.val = p j
      · have hk' : k = Fin.last (p j) := Fin.ext hkl
        rw [hk']
        have hmem : D.verts (longIdx j) (Fin.last (p j)) ∈ V_s :=
          (mem_fenShortVerts_iff D i₀ _).mpr (Or.inl (D.end_mem _))
        simp only [vert, hmem, ↓reduceDIte]
        exact (hpts_ends j).2.symm
      · have hk_lt : k.val < p j := by have := k.isLt; omega
        have hnot : D.verts (longIdx j) k ∉ V_s :=
          (hlong_vert_iff _).mpr ⟨j, k, by omega, hk_lt, rfl⟩
        simp only [vert, hnot, ↓reduceDIte]
        generalize hhex : (hlong_vert_iff (D.verts (longIdx j) k)).mp hnot = hex
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        obtain ⟨hi, hkval⟩ := D.interior_inj (longIdx (Classical.choose hex)) (longIdx j)
          (Classical.choose (Classical.choose_spec hex)) k hspec.1 hspec.2.1
          (by omega) hk_lt hspec.2.2
        have hj : Classical.choose hex = j := Fin.ext (by
          have := congrArg Fin.val hi; simp only [longIdx] at this; omega)
        have hpts_eq : ∀ (j₁ j₂ : Fin t) (hj' : j₁ = j₂) (r₁ : Fin (p j₁ + 1))
            (r₂ : Fin (p j₂ + 1)), r₁.val = r₂.val → pts j₁ r₁ = pts j₂ r₂ := by
          intro j₁ j₂ hj' r₁ r₂ hr; subst hj'; exact congrArg (pts j₁) (Fin.ext hr)
        exact hpts_eq _ j hj _ k hkval
  have hvert_inj : Function.Injective vert := by
    intro u v huv
    by_cases hu : u ∈ V_s <;> by_cases hv : v ∈ V_s
    · simp only [vert, hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (Ds.vertex_injective huv)
    · exfalso
      obtain ⟨j, k, hk0, hkl, rfl⟩ := (hlong_vert_iff v).mp hv
      rw [hvert_long] at huv; simp only [vert, hu, ↓reduceDIte] at huv
      exact hpts_notV₀ j k hk0 hkl (huv ▸ Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
    · exfalso
      obtain ⟨j, k, hk0, hkl, rfl⟩ := (hlong_vert_iff u).mp hu
      rw [hvert_long] at huv; simp only [vert, hv, ↓reduceDIte] at huv
      exact hpts_notV₀ j k hk0 hkl
        (huv.symm ▸ Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
    · obtain ⟨j₁, k₁, hk10, hk1l, rfl⟩ := (hlong_vert_iff u).mp hu
      obtain ⟨j₂, k₂, hk20, hk2l, rfl⟩ := (hlong_vert_iff v).mp hv
      rw [hvert_long, hvert_long] at huv
      obtain ⟨rfl, hk⟩ := hpts_inj j₁ j₂ k₁ k₂ hk10 hk1l hk20 hk2l huv
      exact congrArg (D.verts (longIdx j₁)) (Fin.ext hk)
  -- Every edge `s(u, v)` of `G'` either has both endpoints in `V_s` or is a unique long-path edge.
  have hedge_long : ∀ ⦃u v : V'⦄, G'.Adj u v → ¬ (u ∈ V_s ∧ v ∈ V_s) →
      ∃ (j : Fin t) (k : Fin (p j)),
        s(D.verts (longIdx j) k.castSucc, D.verts (longIdx j) k.succ) = s(u, v) := by
    intro u v hadj hnot
    have hnotF : s(u, v) ∉ F' := by
      intro hm
      have huS : u ∈ S := hfS s(u, v) hm u (Sym2.mem_mk_left u v)
      have hvS : v ∈ S := hfS s(u, v) hm v (Sym2.mem_mk_right u v)
      exact hnot ⟨(mem_fenShortVerts_iff D i₀ _).mpr (Or.inl huS),
        (mem_fenShortVerts_iff D i₀ _).mpr (Or.inl hvS)⟩
    obtain ⟨i, k, hik⟩ := D.edge_surj s(u, v) (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnotF⟩)
    have hi_ge : i₀ ≤ i.val := by
      by_contra hlt; push Not at hlt
      have hmem : ∀ r : Fin (D.len i + 1), D.verts i r ∈ V_s := fun r => by
        by_cases h0 : r.val = 0
        · have hr0 : r = 0 := Fin.ext h0
          rw [hr0]; exact (mem_fenShortVerts_iff D i₀ _).mpr (Or.inl (D.start_mem i))
        · by_cases hl : r.val = D.len i
          · have hrl : r = Fin.last (D.len i) := Fin.ext hl
            rw [hrl]; exact (mem_fenShortVerts_iff D i₀ _).mpr (Or.inl (D.end_mem i))
          · exact (mem_fenShortVerts_iff D i₀ _).mpr
              (Or.inr ⟨i, hlt, r, by omega, by have := r.isLt; omega, rfl⟩)
      rcases Sym2.eq_iff.mp hik with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot ⟨h1 ▸ hmem k.castSucc, h2 ▸ hmem k.succ⟩
      · exact hnot ⟨h2 ▸ hmem k.succ, h1 ▸ hmem k.castSucc⟩
    let j : Fin t := ⟨i.val - i₀, by omega⟩
    have hlj : longIdx j = i := Fin.ext (by simp [longIdx, j]; omega)
    refine ⟨j, Fin.cast (by dsimp only [p]; rw [hlj]) k, ?_⟩
    have hcast : ∀ (i₁ i₂ : Fin D.numPaths) (he : i₁ = i₂) (r : Fin (D.len i₂)),
        s(D.verts i₁ (Fin.cast (by rw [he]) r).castSucc,
          D.verts i₁ (Fin.cast (by rw [he]) r).succ) =
        s(D.verts i₂ r.castSucc, D.verts i₂ r.succ) := by
      intro i₁ i₂ he r; subst he; rfl
    exact (hcast (longIdx j) i hlj k).trans hik
  -- Every segment of `Ds` appears in `S₀` in one of its two orientations.
  have hmem_S₀ : ∀ (a b : (V_s : Set V')) (h : G_s.Adj a b) (r : Fin (Ds.route h).segments),
      ((Ds.route h).point r.castSucc, (Ds.route h).point r.succ) ∈ S₀ ∨
      ((Ds.route h).point r.succ, (Ds.route h).point r.castSucc) ∈ S₀ := by
    intro a b h r
    have he : s(a, b) ∈ G_s.edgeSet := h
    have hq : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq _
    let VsT := (V_s : Set V')
    have hmem_edge : ∀ (pr : VsT × VsT),
        Quot.out s(a, b) = pr → ∀ (hp : G_s.Adj pr.1 pr.2) (k : Fin (Ds.route hp).segments),
        ((Ds.route hp).point k.castSucc, (Ds.route hp).point k.succ) ∈ S₀ := by
      intro pr hpr_eq hp k
      refine Finset.mem_biUnion.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr he, ?_⟩
      simp only [edgeSegs, he, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
      have hreq : ∀ (q : VsT × VsT) (h1 : q = pr) (hq' : G_s.Adj q.1 q.2),
          ∃ m : Fin (Ds.route hq').segments,
            ((Ds.route hq').point m.castSucc, (Ds.route hq').point m.succ) =
              ((Ds.route hp).point k.castSucc, (Ds.route hp).point k.succ) := by
        intro q h1 hq'; subst h1; exact ⟨k, rfl⟩
      exact hreq (Quot.out s(a, b)) hpr_eq _
    generalize hpr_eq : Quot.out s(a, b) = pr at hq
    rcases pr with ⟨p1, p2⟩
    rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      exact Or.inl (hmem_edge (p1, p2) hpr_eq h r)
    · subst h1; subst h2
      right
      have hsym := Ds.route_symm h
      have hrev_mem := hmem_edge (p1, p2) hpr_eq h.symm (Fin.cast (by rw [hsym]; rfl) r.rev)
      have hpt : ∀ (q : Route) (rq : Route) (heq : rq = q.reverse) (m : Fin q.segments),
          (rq.point (Fin.cast (by rw [heq]; rfl) m.rev).castSucc,
           rq.point (Fin.cast (by rw [heq]; rfl) m.rev).succ) =
          (q.point m.succ, q.point m.castSucc) := by
        intro q rq heq m; subst heq
        simp only [Route.reverse]
        have hm_lt : m.val < q.bends + 1 := m.isLt
        have h1' : m.rev.castSucc.rev = m.succ := by
          ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ, Route.segments] at *; omega
        have h2' : m.rev.succ.rev = m.castSucc := by
          ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ, Route.segments] at *; omega
        exact Prod.ext (congrArg q.point h1') (congrArg q.point h2')
      rwa [hpt (Ds.route h) (Ds.route h.symm) hsym r] at hrev_mem
  have honOpen_comm : ∀ a b z : ℂ, OnOpenSeg a b z ↔ OnOpenSeg b a z := fun a b z => by
    simp only [onOpenSeg_iff]
    constructor <;> rintro ⟨s, hs, hzs⟩ <;> refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      ?_⟩ <;> rw [segPt_eq_lineMap] at hzs ⊢ <;>
      simpa [AffineMap.lineMap_apply_one_sub] using hzs
  have honClosed_comm : ∀ a b z : ℂ, OnClosedSeg a b z ↔ OnClosedSeg b a z := fun a b z => by
    simp only [onClosedSeg_iff]
    constructor <;> rintro ⟨s, hs, hzs⟩ <;> refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      ?_⟩ <;> rw [segPt_eq_lineMap] at hzs ⊢ <;>
      simpa [AffineMap.lineMap_apply_one_sub] using hzs
  have hsegVec_line : ∀ a b : ℂ, segVec (Route.line a b) 0 = b - a := fun a b => by
    rw [segVec_eq]
    change (if (0 : Fin 1).succ = 0 then a else b) -
        (if (0 : Fin 1).castSucc = 0 then a else b) = b - a
    simp
  have hline_idx0 : ∀ (a b : ℂ) (k : Fin (Route.line a b).segments), k = 0 := fun a b k => by
    have hlt : k.val < 1 := by simpa [Route.segments, Route.line] using k.isLt
    have h0 : (0 : Fin (Route.line a b).segments).val = 0 := rfl
    exact Fin.ext (by omega)
  have hnot_open_end : ∀ {a b : ℂ}, a ≠ b → ¬ OnOpenSeg a b a ∧ ¬ OnOpenSeg a b b := by
    intro a b hab
    constructor
    · intro h
      obtain ⟨s, hs, hzs⟩ := (onOpenSeg_iff _ _ _).mp h
      rw [segPt_eq] at hzs
      have h0 : s • (b - a) = 0 := by
        have := congrArg (· - a) hzs; simpa [add_sub_cancel_left] using this
      rcases smul_eq_zero.mp h0 with hs0 | hba
      · linarith [hs.1]
      · exact hab (sub_eq_zero.mp hba).symm
    · intro h
      obtain ⟨s, hs, hzs⟩ := (onOpenSeg_iff _ _ _).mp h
      rw [segPt_eq] at hzs
      have h0 : (1 - s) • (b - a) = 0 := by
        have h1 : (1 - s) • (b - a) = b - (a + s • (b - a)) := by
          rw [sub_smul, one_smul]; ring
        rw [h1, hzs, sub_self]
      rcases smul_eq_zero.mp h0 with hs1 | hba
      · linarith [hs.2]
      · exact hab (sub_eq_zero.mp hba).symm
  let routeFn : ∀ ⦃u v : V'⦄, G'.Adj u v → Route := fun u v hadj =>
    if h : u ∈ V_s ∧ v ∈ V_s then Ds.route (u := ⟨u, h.1⟩) (v := ⟨v, h.2⟩) hadj
    else Route.line (vert u) (vert v)
  let D_full : PolylineDrawing G' :=
    { vertex := vert
      route := routeFn
      vertex_injective := hvert_inj
      route_start := fun u v hadj => by
        dsimp only [routeFn]; split_ifs with h
        · rw [Ds.route_start (u := ⟨u, h.1⟩) (v := ⟨v, h.2⟩) hadj]; simp [vert, h.1]
        · rfl
      route_finish := fun u v hadj => by
        dsimp only [routeFn]; split_ifs with h
        · rw [Ds.route_finish (u := ⟨u, h.1⟩) (v := ⟨v, h.2⟩) hadj]; simp [vert, h.2]
        · rfl
      route_symm := fun u v hadj => by
        dsimp only [routeFn]
        by_cases h : u ∈ V_s ∧ v ∈ V_s
        · have h' : v ∈ V_s ∧ u ∈ V_s := ⟨h.2, h.1⟩
          split_ifs
          exact Ds.route_symm (u := ⟨u, h.1⟩) (v := ⟨v, h.2⟩) hadj
        · have h' : ¬ (v ∈ V_s ∧ u ∈ V_s) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
          split_ifs
          dsimp only [Route.line, Route.reverse]
          congr 1; funext i; fin_cases i <;> rfl
      route_simple := fun u v hadj => by
        dsimp only [routeFn]; split_ifs with h
        · exact Ds.route_simple _
        · exact Route.isSimple_line (hvert_inj.ne hadj.ne)
      route_noCollinear := fun u v hadj => by
        dsimp only [routeFn]; split_ifs with h
        · exact Ds.route_noCollinear _
        · exact noCollinearBend_line _ _
      vertex_notMem_interior := fun u v hadj w hw => by
        dsimp only [routeFn] at hw
        split_ifs at hw with h
        · by_cases hwV : w ∈ V_s
          · simp only [vert, hwV, ↓reduceDIte] at hw
            exact Ds.vertex_notMem_interior (u := ⟨u, h.1⟩) (v := ⟨v, h.2⟩) hadj ⟨w, hwV⟩ hw
          · obtain ⟨j, k, hk0, hkl, rfl⟩ := (hlong_vert_iff w).mp hwV
            rw [hvert_long] at hw
            obtain ⟨r, s, hs, _, _, heq⟩ := (mem_routeInterior_iff _ _).mp hw
            have hon : OnClosedSeg ((Ds.route (u := ⟨u, h.1⟩) (v :=
              ⟨v, h.2⟩) hadj).point r.castSucc)
                ((Ds.route (u := ⟨u, h.1⟩) (v := ⟨v, h.2⟩) hadj).point r.succ) (pts j k) :=
              (onClosedSeg_iff _ _ _).mpr ⟨s, hs, (segPt_eq_lineMap _ _ s).trans heq⟩
            rcases hmem_S₀ ⟨u, h.1⟩ ⟨v, h.2⟩ hadj r with hmem | hmem
            · exact hpts_notS₀ j k hk0 hkl _ hmem hon
            · exact hpts_notS₀ j k hk0 hkl _ hmem ((honClosed_comm _ _ _).mp hon)
        · rw [mem_routeInterior_line_iff] at hw
          obtain ⟨j, k, hjk⟩ := hedge_long hadj h
          have hon_jk : OnOpenSeg (pts j k.castSucc) (pts j k.succ) (vert w) := by
            rcases Sym2.eq_iff.mp hjk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rwa [← h1, ← h2, hvert_long, hvert_long] at hw
            · rw [← h1, ← h2, hvert_long, hvert_long] at hw
              exact (honOpen_comm _ _ _).mp hw
          by_cases hwV : w ∈ V_s
          · simp only [vert, hwV, ↓reduceDIte] at hon_jk
            exact hpts_noV₀ j k (Ds.vertex ⟨w, hwV⟩)
              (Finset.mem_image.mpr ⟨⟨w, hwV⟩, Finset.mem_univ _, rfl⟩) hon_jk
          · obtain ⟨j', k', hk'0, hk'l, rfl⟩ := (hlong_vert_iff w).mp hwV
            rw [hvert_long] at hon_jk
            have hne_end : pts j' k' ≠ pts j k.castSucc ∧ pts j' k' ≠ pts j k.succ :=
              ⟨fun heq => (hnot_open_end (hpts_seg_ne j k)).1 (heq ▸ hon_jk),
               fun heq => (hnot_open_end (hpts_seg_ne j k)).2 (heq ▸ hon_jk)⟩
            let k₂ : Fin (p j') := ⟨k'.val - 1, by omega⟩
            have hk₂_succ : k₂.succ = k' := Fin.ext (by simp [k₂]; omega)
            have hne_jk : j ≠ j' ∨ k.val ≠ k₂.val := by
              by_contra hnot; push Not at hnot
              obtain ⟨rfl, hkval⟩ := hnot
              have hval_k : k'.val = k.succ.val := by
                have hsuc : k.succ.val = k.val + 1 := rfl
                have hk2v : k₂.val = k'.val - 1 := rfl
                omega
              exact hne_end.2 (congrArg (pts j) (Fin.ext hval_k))
            exact (hpts_new j j' k k₂ hne_jk).2.1 (hk₂_succ ▸ hon_jk) }
  -- Helper: crossing between a `V_s` edge and a long edge gives proper crossing + orthogonality.
  have hcross_old_long : ∀ ⦃u₁ v₁ u₂ v₂ : V'⦄ (h₁ : G'.Adj u₁ v₁) (h₂ : G'.Adj u₂ v₂)
      (hV₁ : u₁ ∈ V_s ∧ v₁ ∈ V_s) (hV₂ : ¬ (u₂ ∈ V_s ∧ v₂ ∈ V_s))
      (i : Fin (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁).segments)
      (k : Fin (Route.line (vert u₂) (vert v₂)).segments) (s w : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → w ∈ Set.Icc (0 : ℝ) 1 →
      (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁).eval i s =
        (Route.line (vert u₂) (vert v₂)).eval k w →
      (Route.line (vert u₂) (vert v₂)).eval k w ∈ routeInterior (Route.line (vert u₂) (vert v₂)) →
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ w ∈ Set.Ioo (0 : ℝ) 1 ∧
        Orthogonal (segVec (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁) i)
          (segVec (Route.line (vert u₂) (vert v₂)) k) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hV₁ hV₂ i k s w hs hw heq hk_int
    have hk0 : k = 0 := hline_idx0 _ _ k
    subst hk0
    have hw_open : w ∈ Set.Ioo (0 : ℝ) 1 := by
      have hw0 : w ≠ 0 := by
        intro h0; subst h0
        have hpt : (Route.line (vert u₂) (vert v₂)).eval 0 0 = vert u₂ := by
          rw [Route.eval_line]; simp
        rw [hpt, mem_routeInterior_line_iff] at hk_int
        exact (hnot_open_end (hvert_inj.ne h₂.ne)).1 hk_int
      have hw1 : w ≠ 1 := by
        intro h1; subst h1
        have hpt : (Route.line (vert u₂) (vert v₂)).eval 0 1 = vert v₂ := by
          rw [Route.eval_line]; simp
        rw [hpt, mem_routeInterior_line_iff] at hk_int
        exact (hnot_open_end (hvert_inj.ne h₂.ne)).2 hk_int
      exact ⟨lt_of_le_of_ne hw.1 hw0.symm, lt_of_le_of_ne hw.2 hw1⟩
    obtain ⟨j, r, hjr⟩ := hedge_long h₂ hV₂
    set p1 := (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁).point i.castSucc
    set p2 := (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁).point i.succ
    have hev_eq : segPt p1 p2 s = segPt (vert u₂) (vert v₂) w := by
      rw [segPt_eq_lineMap, segPt_eq_lineMap]
      have h1' : AffineMap.lineMap p1 p2 s =
          (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁).eval i s := rfl
      exact h1'.trans (heq.trans (Route.eval_line _ _ 0 w))
    have hcross_seg : ∀ (a b : ℂ) (t' : ℝ), (a, b) ∈ S₀ → t' ∈ Set.Icc (0 : ℝ) 1 →
        segPt a b t' = segPt (vert u₂) (vert v₂) w →
        t' ∈ Set.Ioo (0 : ℝ) 1 ∧ Orthogonal (b - a) (vert v₂ - vert u₂) := by
      intro a b t' hab ht' hteq
      have ht0 : t' ≠ 0 := by
        intro h0; subst h0; rw [segPt_zero] at hteq
        have hon : OnOpenSeg (vert u₂) (vert v₂) a :=
          (onOpenSeg_iff _ _ _).mpr ⟨w, hw_open, hteq.symm⟩
        rcases Sym2.eq_iff.mp hjr with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb, hvert_long j r.castSucc, hvert_long j r.succ] at hon
          exact (hpts_old j r (a, b) hab).1 hon
        · rw [← ha, ← hb, hvert_long j r.castSucc, hvert_long j r.succ] at hon
          exact (hpts_old j r (a, b) hab).1 ((honOpen_comm _ _ _).mp hon)
      have ht1 : t' ≠ 1 := by
        intro h1; subst h1; rw [segPt_one] at hteq
        have hon : OnOpenSeg (vert u₂) (vert v₂) b :=
          (onOpenSeg_iff _ _ _).mpr ⟨w, hw_open, hteq.symm⟩
        rcases Sym2.eq_iff.mp hjr with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb, hvert_long j r.castSucc, hvert_long j r.succ] at hon
          exact (hpts_old j r (a, b) hab).2.1 hon
        · rw [← ha, ← hb, hvert_long j r.castSucc, hvert_long j r.succ] at hon
          exact (hpts_old j r (a, b) hab).2.1 ((honOpen_comm _ _ _).mp hon)
      have ht_oo : t' ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht'.1 ht0.symm, lt_of_le_of_ne ht'.2 ht1⟩
      refine ⟨ht_oo, ?_⟩
      rcases Sym2.eq_iff.mp hjr with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [← ha, ← hb, hvert_long j r.castSucc, hvert_long j r.succ] at hteq ⊢
        have horth := ((segRightAngleCrosses_iff _ _ _ _).mp
          ((hpts_old j r (a, b) hab).2.2 w hw_open t' ht_oo hteq.symm)).2
        rw [orthogonal_iff, dot2_comm, ← orthogonal_iff]; exact horth
      · rw [← ha, ← hb, hvert_long j r.castSucc, hvert_long j r.succ] at hteq ⊢
        have hteq' : segPt (pts j r.castSucc) (pts j r.succ) (1 - w) = segPt a b t' := by
          rw [segPt_eq_lineMap, AffineMap.lineMap_apply_one_sub, ← segPt_eq_lineMap]
          exact hteq.symm
        have horth := ((segRightAngleCrosses_iff _ _ _ _).mp
          ((hpts_old j r (a, b) hab).2.2 (1 - w) ⟨by linarith [hw_open.2], by linarith [hw_open.1]⟩
            t' ht_oo hteq')).2
        rw [orthogonal_iff] at horth ⊢
        have hneg : pts j r.castSucc - pts j r.succ = -(pts j r.succ - pts j r.castSucc) := by ring
        rw [hneg, dot2_neg_right, dot2_comm, horth, neg_zero]
    rcases hmem_S₀ ⟨u₁, hV₁.1⟩ ⟨v₁, hV₁.2⟩ h₁ i with hmem | hmem
    · obtain ⟨hs_oo, horth⟩ := hcross_seg p1 p2 s hmem hs hev_eq
      exact ⟨hs_oo, hw_open, by rw [segVec_eq, hsegVec_line]; exact horth⟩
    · have hev' : segPt p2 p1 (1 - s) = segPt (vert u₂) (vert v₂) w := by
        rw [segPt_eq_lineMap, AffineMap.lineMap_apply_one_sub, ← segPt_eq_lineMap]; exact hev_eq
      obtain ⟨hs'_oo, horth⟩ := hcross_seg p2 p1 (1 - s) hmem
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ hev'
      refine ⟨⟨by linarith [hs'_oo.2], by linarith [hs'_oo.1]⟩, hw_open, ?_⟩
      rw [segVec_eq, hsegVec_line, orthogonal_iff]
      rw [orthogonal_iff] at horth
      have hneg : p2 - p1 = -(p1 - p2) := by ring
      rw [hneg, dot2_neg_left, horth, neg_zero]
  refine (hasBRACDrawing_iff G' b β).mpr ⟨D_full, ?_, ?_, ?_⟩
  · rw [D_full.isRAC_iff]
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hrac_rw : ∀ (r₁ r₂ : Route), D_full.route h₁ = r₁ → D_full.route h₂ = r₂ →
        (∀ (i : Fin r₁.segments) (j : Fin r₂.segments) (s w : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 → w ∈ Set.Icc (0 : ℝ) 1 →
          r₁.eval i s = r₂.eval j w →
          r₁.eval i s ∈ routeInterior r₁ → r₂.eval j w ∈ routeInterior r₂ →
          s ∈ Set.Ioo (0 : ℝ) 1 ∧ w ∈ Set.Ioo (0 : ℝ) 1 ∧
            Orthogonal (segVec r₁ i) (segVec r₂ j)) →
        ∀ (i : Fin (D_full.route h₁).segments) (j : Fin (D_full.route h₂).segments) (s w : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 → w ∈ Set.Icc (0 : ℝ) 1 →
          (D_full.route h₁).eval i s = (D_full.route h₂).eval j w →
          (D_full.route h₁).eval i s ∈ routeInterior (D_full.route h₁) →
          (D_full.route h₂).eval j w ∈ routeInterior (D_full.route h₂) →
          s ∈ Set.Ioo (0 : ℝ) 1 ∧ w ∈ Set.Ioo (0 : ℝ) 1 ∧
            Orthogonal (segVec (D_full.route h₁) i) (segVec (D_full.route h₂) j) := by
      intro r₁ r₂ hr1 hr2 hgoal; subst hr1; subst hr2; exact hgoal
    by_cases hV₁ : u₁ ∈ V_s ∧ v₁ ∈ V_s <;> by_cases hV₂ : u₂ ∈ V_s ∧ v₂ ∈ V_s
    · refine hrac_rw (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁)
        (Ds.route (u := ⟨u₂, hV₂.1⟩) (v := ⟨v₂, hV₂.2⟩) h₂)
        (by dsimp only [D_full, routeFn]; split_ifs; rfl)
        (by dsimp only [D_full, routeFn]; split_ifs; rfl) ?_
      intro i j s w hs hw heq hi hj
      have hne' : s((⟨u₁, hV₁.1⟩ : (V_s : Set V')), ⟨v₁, hV₁.2⟩) ≠
          s(⟨u₂, hV₂.1⟩, ⟨v₂, hV₂.2⟩) := fun hm =>
        hne (by simpa using congrArg (Sym2.map Subtype.val) hm)
      exact (Ds.isRAC_iff.mp hDs.rac) (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩)
        (u' := ⟨u₂, hV₂.1⟩) (v' := ⟨v₂, hV₂.2⟩) h₁ h₂ hne' i j s w hs hw heq hi hj
    · refine hrac_rw (Ds.route (u := ⟨u₁, hV₁.1⟩) (v := ⟨v₁, hV₁.2⟩) h₁)
        (Route.line (vert u₂) (vert v₂))
        (by dsimp only [D_full, routeFn]; split_ifs; rfl)
        (by dsimp only [D_full, routeFn]; split_ifs; rfl) ?_
      intro i j s w hs hw heq _ hj
      exact hcross_old_long h₁ h₂ hV₁ hV₂ i j s w hs hw heq hj
    · refine hrac_rw (Route.line (vert u₁) (vert v₁))
        (Ds.route (u := ⟨u₂, hV₂.1⟩) (v := ⟨v₂, hV₂.2⟩) h₂)
        (by dsimp only [D_full, routeFn]; split_ifs; rfl)
        (by dsimp only [D_full, routeFn]; split_ifs; rfl) ?_
      intro i j s w hs hw heq hi _
      obtain ⟨hw', hs', horth⟩ := hcross_old_long h₂ h₁ hV₂ hV₁ j i w s hw hs heq.symm hi
      exact ⟨hs', hw', by rw [orthogonal_iff, dot2_comm, ← orthogonal_iff]; exact horth⟩
    · refine hrac_rw (Route.line (vert u₁) (vert v₁)) (Route.line (vert u₂) (vert v₂))
        (by dsimp only [D_full, routeFn]; split_ifs; rfl)
        (by dsimp only [D_full, routeFn]; split_ifs; rfl) ?_
      intro i j s w hs hw heq hi hj
      have hi0 : i = 0 := hline_idx0 _ _ i
      have hj0 : j = 0 := hline_idx0 _ _ j
      subst hi0; subst hj0
      have hopen : ∀ {a b : ℂ} {t' : ℝ}, a ≠ b → t' ∈ Set.Icc (0 : ℝ) 1 →
          (Route.line a b).eval 0 t' ∈ routeInterior (Route.line a b) → t' ∈ Set.Ioo (0 : ℝ) 1 := by
        intro a b t' hab ht' hint
        have h0 : t' ≠ 0 := by
          intro h; subst h; rw [Route.eval_line] at hint; simp only [AffineMap.lineMap_apply_zero,
            mem_routeInterior_line_iff] at hint
          exact (hnot_open_end hab).1 hint
        have h1 : t' ≠ 1 := by
          intro h; subst h; rw [Route.eval_line] at hint; simp only [AffineMap.lineMap_apply_one,
            mem_routeInterior_line_iff] at hint
          exact (hnot_open_end hab).2 hint
        exact ⟨lt_of_le_of_ne ht'.1 h0.symm, lt_of_le_of_ne ht'.2 h1⟩
      have hs_oo := hopen (hvert_inj.ne h₁.ne) hs hi
      have hw_oo := hopen (hvert_inj.ne h₂.ne) hw hj
      refine ⟨hs_oo, hw_oo, ?_⟩
      obtain ⟨j₁, r₁, hjr₁⟩ := hedge_long h₁ hV₁
      obtain ⟨j₂, r₂, hjr₂⟩ := hedge_long h₂ hV₂
      have hne_jr : j₁ ≠ j₂ ∨ r₁.val ≠ r₂.val := by
        by_contra hnot; push Not at hnot
        obtain ⟨rfl, hr⟩ := hnot
        have : r₁ = r₂ := Fin.ext hr
        subst this
        exact hne (hjr₁.symm.trans hjr₂)
      have hev : segPt (vert u₁) (vert v₁) s = segPt (vert u₂) (vert v₂) w := by
        rw [segPt_eq_lineMap, segPt_eq_lineMap]
        exact (Route.eval_line _ _ 0 s).symm.trans (heq.trans (Route.eval_line _ _ 0 w))
      rw [hsegVec_line, hsegVec_line]
      have hsym_seg : ∀ (a b : ℂ) (x y : ℂ) (t' : ℝ),
          t' ∈ Set.Ioo (0 : ℝ) 1 → (s(a, b) = s(x, y)) →
          ∃ t'' ∈ Set.Ioo (0 : ℝ) 1, segPt a b t' = segPt x y t'' ∧
            (b - a = y - x ∨ b - a = -(y - x)) := by
        intro a b x y t' ht' hxy
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t', ht', rfl, Or.inl rfl⟩
        · exact ⟨1 - t', ⟨by linarith [ht'.2], by linarith [ht'.1]⟩,
            by rw [segPt_eq_lineMap, segPt_eq_lineMap, AffineMap.lineMap_apply_one_sub],
            Or.inr (by ring)⟩
      have hxy1 : s(vert u₁, vert v₁) = s(pts j₁ r₁.castSucc, pts j₁ r₁.succ) := by
        rw [← hvert_long j₁ r₁.castSucc, ← hvert_long j₁ r₁.succ]
        exact (congrArg (Sym2.map vert) hjr₁).symm
      have hxy2 : s(vert u₂, vert v₂) = s(pts j₂ r₂.castSucc, pts j₂ r₂.succ) := by
        rw [← hvert_long j₂ r₂.castSucc, ← hvert_long j₂ r₂.succ]
        exact (congrArg (Sym2.map vert) hjr₂).symm
      obtain ⟨s', hs', heqs', hdir1⟩ := hsym_seg _ _ _ _ s hs_oo hxy1
      obtain ⟨w', hw', heqw', hdir2⟩ := hsym_seg _ _ _ _ w hw_oo hxy2
      have horth := ((segRightAngleCrosses_iff _ _ _ _).mp
        ((hpts_new j₁ j₂ r₁ r₂ hne_jr).2.2 s' hs' w' hw' (heqs'.symm.trans (hev.trans heqw')))).2
      rw [orthogonal_iff] at horth ⊢
      rcases hdir1 with hd1 | hd1 <;> rcases hdir2 with hd2 | hd2 <;>
        rw [hd1, hd2] <;> simp only [dot2_neg_left, dot2_neg_right, neg_zero, horth]
  · intro u v hadj
    dsimp only [D_full, routeFn]
    split_ifs with h
    · exact hDs.edge_le (u := ⟨u, h.1⟩) (v := ⟨v, h.2⟩) hadj
    · exact Nat.zero_le _
  · have htot : D_full.totalBends = Ds.totalBends := by
      rw [D_full.totalBends_eq_sum, Ds.totalBends_eq_sum]
      let f : G_s.edgeSet → G'.edgeSet := fun e =>
        ⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v => exact he⟩
      have hf_inj : Function.Injective f := fun e₁ e₂ h =>
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      have hzero : ∀ e : G'.edgeSet, e ∉ Finset.univ.image f → D_full.edgeBends e = 0 := by
        rintro ⟨e, he⟩ hnot
        induction e using Sym2.ind with
        | _ u v =>
          have h1 : G'.Adj u v := he
          change D_full.edgeBends ⟨s(u, v), h1⟩ = 0
          rw [D_full.edgeBends_mk h1]
          dsimp only [D_full, routeFn]
          split_ifs with h
          · exfalso; apply hnot
            exact Finset.mem_image.mpr ⟨⟨s(⟨u, h.1⟩, ⟨v, h.2⟩), h1⟩, Finset.mem_univ _,
              Subtype.ext rfl⟩
          · rfl
      have hval : ∀ e : G_s.edgeSet, D_full.edgeBends (f e) = Ds.edgeBends e := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have h1 : G_s.Adj u v := he
          have h2 : G'.Adj u.1 v.1 := he
          change D_full.edgeBends ⟨s(u.1, v.1), h2⟩ = Ds.edgeBends ⟨s(u, v), h1⟩
          rw [D_full.edgeBends_mk h2, Ds.edgeBends_mk h1]
          have hV : u.1 ∈ V_s ∧ v.1 ∈ V_s := ⟨u.2, v.2⟩
          dsimp only [D_full, routeFn]
          split_ifs; rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
        (fun e _ hnot => hzero e hnot), Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
      exact Finset.sum_congr rfl fun e _ => hval e
    exact htot.le.trans hDs.total_le

/-! ### 4. Theorem 2: Feedback Edge Number Kernel -/

/-- Existence of a feedback-edge kernel vertex set `K ⊆ V` given any feedback edge set `F` of `G`
(`main.tex:359-550`). -/
theorem exists_fen_kernel_of_fes {V : Type*} [Finite V]
    (G : SimpleGraph V) {F : Finset (Sym2 V)}
    (hF : IsFeedbackEdgeSet G (F : Set (Sym2 V))) :
    ∃ K : Finset V,
      (∀ (b : ℕ) (β : Sym2 V → Fin 4),
        HasBRACDrawing (G.induce (K : Set V)) b
          (fun e => β (Sym2.map Subtype.val e)) ↔ HasBRACDrawing G b β) ∧
      (let _ : DecidableRel G.Adj := Classical.decRel _
       K.card + (G.induce (K : Set V)).edgeFinset.card ≤
         (36 * F.card) ^ (4 * F.card)) := by
  classical
  let _ := Fintype.ofFinite V
  let C := twoCoreVerts G
  let G' := G.induce (C : Set V)
  let F' : Finset (Sym2 (C : Set V)) :=
    Finset.univ.filter fun e => Sym2.map Subtype.val e ∈ F ∧ e ∈ G'.edgeSet
  have hF'_sub : F'.card ≤ F.card := by
    calc F'.card = (F'.image (Sym2.map Subtype.val)).card :=
          (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ F.card := Finset.card_le_card fun e he => by
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          exact (Finset.mem_filter.mp he').2.1
  have hT : (G'.deleteEdges (F' : Set (Sym2 (C : Set V)))).IsAcyclic := by
    intro u c hc
    let hom : G'.deleteEdges (F' : Set (Sym2 (C : Set V))) →g
        G.deleteEdges (F : Set (Sym2 V)) :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy => SimpleGraph.deleteEdges_adj.mpr
          ⟨show G.Adj x.1 y.1 from hxy.1, fun hm => by
            apply hxy.2
            exact ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_coe.mp hm, show s(x, y) ∈ G'.edgeSet from hxy.1⟩,
              hxy.1.ne⟩⟩ }
    exact ((isFeedbackEdgeSet_iff G _).mp hF).2 (c.map hom) (hc.map Subtype.val_injective)
  by_cases hne : F'.Nonempty
  · have hF'_is : IsFeedbackEdgeSet G' (F' : Set (Sym2 (C : Set V))) :=
      (isFeedbackEdgeSet_iff G' _).mpr ⟨fun e he => (Finset.mem_filter.mp he).2.2, hT⟩
    let S := specialVerts G' F'
    let D₀ := Classical.choice (exists_forestPathDecomp _ hT S
      (fun v hv => degree_eq_two_of_not_mem_specialVerts (two_le_degree_twoCore G) hv))
    let D := D₀.sort
    let i₀ := fenCutoff F'.card D.len
    let V_s := fenShortVerts D i₀
    let K := V_s.image Subtype.val
    let eIso : G.induce (K : Set V) ≃g G'.induce (V_s : Set (C : Set V)) :=
      { toFun := fun x =>
          let hxC : x.1 ∈ C := by
            obtain ⟨y, _, hy⟩ := Finset.mem_image.mp x.2; exact hy ▸ y.2
          ⟨⟨x.1, hxC⟩, by
            obtain ⟨y, hyV, hy⟩ := Finset.mem_image.mp x.2
            have hyeq : (⟨x.1, hxC⟩ : (C : Set V)) = y := Subtype.ext hy.symm
            exact hyeq.symm ▸ hyV⟩
        invFun := fun y => ⟨y.1.1, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    refine ⟨K, ?_, ?_⟩
    · intro b β
      constructor
      · intro hK
        have hVs : HasBRACDrawing (G'.induce (V_s : Set (C : Set V))) b
            (fun e => β (Sym2.map Subtype.val (Sym2.map Subtype.val e))) := by
          have h1 := (hasBRACDrawing_iso_iff eIso (b := b)
            (β := fun e => β (Sym2.map Subtype.val (Sym2.map Subtype.val e)))).mp
          apply h1
          have hfun : (fun e : Sym2 (K : Set V) =>
              β (Sym2.map Subtype.val (Sym2.map Subtype.val (Sym2.map eIso e)))) =
              (fun e => β (Sym2.map Subtype.val e)) := by
            funext e; induction e using Sym2.ind with | _ x y => rfl
          rwa [hfun]
        have hfS : ∀ e ∈ F', ∀ v ∈ e, v ∈ S := fun e he v hv =>
          (mem_specialVerts_iff G' F' v).mpr (Or.inl ((mem_fEndpts_iff F' v).mpr ⟨e, he, hv⟩))
        have hG' : HasBRACDrawing G' b (fun e => β (Sym2.map Subtype.val e)) :=
          hasBRACDrawing_of_fenShort hne hfS D D₀.monotone_sort_len hVs
        exact (hasBRACDrawing_twoCore_iff (G := G)).mp hG'
      · exact hasBRACDrawing_induce
    · have hp0 : 1 ≤ F'.card := Finset.card_pos.mpr hne
      have hS_le : S.card ≤ 4 * F'.card - 2 :=
        card_specialVerts_le (two_le_degree_twoCore G) hF'_is hne
      have hS_ne : S.Nonempty := by
        obtain ⟨e, he⟩ := hne
        induction e using Sym2.ind with
        | _ u v =>
          exact ⟨u, (mem_specialVerts_iff G' F' u).mpr
            (Or.inl ((mem_fEndpts_iff F' u).mpr ⟨s(u, v), he, Sym2.mem_mk_left u v⟩))⟩
      have hℓ_le : D.numPaths ≤ 4 * F'.card - 3 := by
        have := D.numPaths_le hS_ne; omega
      have hSum_le := fenShortEdgeSum_le hp0 hℓ_le D.len
      have hV_card : K.card = V_s.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hE_card : (G.induce (K : Set V)).edgeFinset.card =
          (G'.induce (V_s : Set (C : Set V))).edgeFinset.card := by
        refine Finset.card_bij (fun e _ => Sym2.map eIso e) (fun e he => ?_)
          (fun _ _ _ _ h => Sym2.map.injective eIso.injective h) (fun e he => ?_)
        · induction e using Sym2.ind with
          | _ u v =>
            exact SimpleGraph.mem_edgeFinset.mpr
              (eIso.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he))
        · induction e using Sym2.ind with
          | _ u v =>
            refine ⟨s(eIso.symm u, eIso.symm v), SimpleGraph.mem_edgeFinset.mpr ?_, by simp⟩
            have : (G'.induce (V_s : Set (C : Set V))).Adj (eIso (eIso.symm u))
                (eIso (eIso.symm v)) := by
              simpa using SimpleGraph.mem_edgeFinset.mp he
            exact eIso.map_rel_iff.mp this
      have hVs_le : V_s.card ≤ S.card + fenShortEdgeSum F'.card D.len (fenCutoff F'.card D.len) :=
        card_fenShortVerts_le D F'.card i₀
      have hEs_le : (G'.induce (V_s : Set (C : Set V))).edgeFinset.card ≤
          fenShortEdgeSum F'.card D.len (fenCutoff F'.card D.len) := by
        have h1 := card_edgeFinset_fenShort_le D D₀.monotone_sort_len hp0
        convert h1 using 1
        dsimp only [V_s, i₀]
        congr 1
      have hbound1 : K.card + (G.induce (K : Set V)).edgeFinset.card ≤
          (36 * F'.card) ^ (4 * F'.card) := by
        rw [hV_card, hE_card]
        have harith := fen_kernel_size_arith hp0 hℓ_le hSum_le
        omega
      have hmono_pow : (36 * F'.card) ^ (4 * F'.card) ≤ (36 * F.card) ^ (4 * F.card) :=
        (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      exact hbound1.trans hmono_pow
  · have hF'_empty : F' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hG'_acyc : G'.IsAcyclic := by
      have hdel : G'.deleteEdges (F' : Set (Sym2 (C : Set V))) = G' := by
        rw [hF'_empty]; simp
      rwa [hdel] at hT
    have hC_empty : C = ∅ := by
      by_contra hCne
      obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCne
      have hcc : 1 ≤ Nat.card G'.ConnectedComponent := by
        have : Nonempty G'.ConnectedComponent := ⟨G'.connectedComponentMk ⟨v₀, hv₀⟩⟩
        exact Nat.card_pos
      have hec := card_edgeFinset_add_card_cc_of_isAcyclic hG'_acyc
      have hsum : 2 * Fintype.card (C : Set V) ≤ ∑ v : (C : Set V), G'.degree v := by
        calc 2 * Fintype.card (C : Set V) = ∑ _v : (C : Set V), 2 := by simp [mul_comm]
          _ ≤ ∑ v : (C : Set V), G'.degree v :=
              Finset.sum_le_sum fun v _ => two_le_degree_twoCore G v
      have hhand := G'.sum_degrees_eq_twice_card_edges
      omega
    refine ⟨∅, ?_, ?_⟩
    · intro b β
      rw [← hC_empty]
      exact hasBRACDrawing_twoCore_iff (G := G)
    · have hE0 : (G.induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_)
        induction e using Sym2.ind with | _ u _ => exact Finset.notMem_empty u.1 u.2
      simp [hE0]

/-- **Theorem 2 (`main.tex:549`)**: Every finite graph `G` admits an induced subgraph kernel
`G.induce K` with `|V(G')| + |E(G')| ≤ (36 * fe(G)) ^ (4 * fe(G))` that preserves the existence
of a `b`-bend `β`-restricted RAC drawing for every `b` and `β`. -/
theorem exists_fen_kernel {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ K : Finset V,
      (∀ (b : ℕ) (β : Sym2 V → Fin 4),
        HasBRACDrawing (G.induce (K : Set V)) b (fun e => β (Sym2.map Subtype.val e)) ↔
          HasBRACDrawing G b β) ∧
      (let _ : DecidableRel G.Adj := Classical.decRel _
       K.card + (G.induce (K : Set V)).edgeFinset.card ≤
         (36 * feedbackEdgeNum G) ^ (4 * feedbackEdgeNum G)) := by
  obtain ⟨F, hF, hcard⟩ := exists_finset_isFeedbackEdgeSet_card_eq G
  rw [← hcard]
  exact exists_fen_kernel_of_fes G hF

end Papers.arxiv_2308_10600
