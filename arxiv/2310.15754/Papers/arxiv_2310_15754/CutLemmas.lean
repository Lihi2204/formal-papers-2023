module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Linear MIM-width of the
   Square of Trees", arXiv:2310.15754, https://arxiv.org/abs/2310.15754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15754.Defs

/-!
# Cut and Graph-Power Structural Lemmas (Lemmas 3 and 4)

This module proves Lemmas 3 and 4 from Section 3 of Svein Høgemo,
*Linear MIM-width of the Square of Trees* (`arXiv:2310.15754`, `main.tex:105-127`),
unconditionally under standard Lean axioms, together with shared walk-crossing helpers:

- **Walk-crossing helpers**: `walk_exists_crossing_edge`, `walk_exists_crossing_edge_edist`.
- **Lemma 3 (`\label{threeparts}`, due to Vågset, `main.tex:105-116`)**:
  `linearMimWidth_gt_of_three_parts` and `lemma3_three_parts`.
- **Lemma 4 (special case of Jaffke–Kwon–Telle 2019, Theorem 5, `main.tex:120-127`)**:
  `mim_cutGraph_graphPower_le_two_mul`, `layoutMimWidth_graphPower_le_two_mul`, and
  `linearMimWidth_graphPower_le_two_mul`.
-/

public section

namespace Papers.arxiv_2310_15754

open SimpleGraph

/-! ### 1. Walk Crossing and Matching Augmentation Helpers -/

section WalkHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Any walk starting in `S` and ending outside `S` contains an edge crossing from `S` to `Sᶜ`
whose endpoints lie in `p.support`. -/
theorem walk_exists_crossing_edge {S : Set V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y : V, x ∈ p.support ∧ y ∈ p.support ∧ G.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a c b hac q ih =>
    by_cases hc : c ∈ S
    · obtain ⟨x, y, hx, hy, hxy, hxS, hyS⟩ := ih hc hv
      exact ⟨x, y, List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy, hxy, hxS, hyS⟩
    · exact ⟨a, c, List.mem_cons_self, List.mem_cons_of_mem a q.start_mem_support, hac, hu, hc⟩

/-- Any walk starting in `S` and ending outside `S` contains a crossing edge `(x, y)` with
`G.edist u x + 1 + G.edist y v ≤ p.length`. -/
theorem walk_exists_crossing_edge_edist {S : Set V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y : V, x ∈ S ∧ y ∉ S ∧ G.Adj x y ∧ G.edist u x + 1 + G.edist y v ≤ p.length := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a c b hac q ih =>
    by_cases hc : c ∈ S
    · obtain ⟨x, y, hxS, hyS, hxy, hle⟩ := ih hc hv
      refine ⟨x, y, hxS, hyS, hxy, ?_⟩
      calc
        G.edist a x + 1 + G.edist y b
            ≤ (G.edist a c + G.edist c x) + 1 + G.edist y b := by
              gcongr; exact G.edist_triangle
        _ = 1 + (G.edist c x + 1 + G.edist y b) := by
              rw [G.edist_eq_one_iff_adj.mpr hac]; ac_rfl
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add_right hle 1
        _ = ((Walk.cons hac q).length : ℕ∞) := by simp [add_comm]
    · refine ⟨a, c, hu, hc, hac, ?_⟩
      rw [G.edist_self, zero_add, Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add_left q.edist_le 1

/-- Augmenting an indexed `k`-edge induced matching of `cutGraph G S` by one nonadjacent crossing
edge yields a `(k + 1)`-edge induced matching of `cutGraph G S`. -/
private lemma succ_le_mim_cutGraph_of_augment [Finite V] {S : Set V} {k : ℕ}
    {a b : Fin k → V}
    (hab : ∀ i, a i ∈ S ∧ b i ∉ S ∧ G.Adj (a i) (b i))
    (hsep : ∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j ∧ ¬ G.Adj (a i) (b j))
    {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y)
    (hdisj : ∀ i, x ≠ a i ∧ y ≠ b i ∧ ¬ G.Adj x (b i) ∧ ¬ G.Adj (a i) y) :
    k + 1 ≤ mim (cutGraph G S) := by
  rw [le_mim_cutGraph_iff]
  refine ⟨Fin.snoc a x, Fin.snoc b y, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using ⟨hx, hy, hxy⟩
    · intro j
      simpa [Fin.snoc_castSucc] using hab j
  · intro i j
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · intro hij; exact (hij rfl).elim
    · intro j' _
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        ⟨(hdisj j').1, (hdisj j').2.1, (hdisj j').2.2.1⟩
    · intro i' _
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        ⟨(hdisj i').1.symm, (hdisj i').2.1.symm, (hdisj i').2.2.2⟩
    · intro j' i' hij
      have hne' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
      simpa [Fin.snoc_castSucc] using hsep i' j' hne'

end WalkHelpers

/-! ### 2. Lemma 3 (Vågset's Three-Parts Lemma, `main.tex:105-116`) -/

section Lemma3

variable {V : Type*}

/-- **Lemma 3** (`\label{threeparts}`, due to Vågset, `main.tex:105-116`), indexed on `Fin 3`:
if `C 0, C 1, C 2` are connected induced subgraphs of `G` with pairwise distance at least `2`,
each of linear MIM-width at least `k`, and between every pair `C i, C j` there is a walk avoiding
the closed neighborhood `N_G[C m]` of the third subgraph, then `k < linearMimWidth G`. -/
theorem linearMimWidth_gt_of_three_parts [Finite V] {G : SimpleGraph V}
    {C : Fin 3 → Set V} {k : ℕ}
    (hconn : ∀ i : Fin 3, (G.induce (C i)).Connected)
    (hdist : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, (2 : ℕ∞) ≤ G.edist u v)
    (hlmw : ∀ i : Fin 3, k ≤ linearMimWidth (G.induce (C i)))
    (hpath : ∀ i j m : Fin 3, i ≠ j → m ≠ i → m ≠ j →
      ∃ u ∈ C i, ∃ v ∈ C j, ∃ p : G.Walk u v,
        ∀ w ∈ p.support, w ∉ closedNeighborSetOfSet G (C m)) :
    k < linearMimWidth G := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    change 1 ≤ linearMimWidth G
    rw [one_le_linearMimWidth_iff]
    obtain ⟨u, hu, v, hv, p, -⟩ := hpath 0 1 2 (by decide) (by decide) (by decide)
    have hne : u ≠ v :=
      fun heq ↦ Set.disjoint_left.mp (two_le_edist_between_iff.mp (hdist 0 1 (by decide))).1
        hu (heq ▸ hv)
    cases p with
    | nil => exact (hne rfl).elim
    | cons hadj _ => exact ⟨u, _, hadj⟩
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    change k + 1 ≤ linearMimWidth G
    rw [le_linearMimWidth_iff]
    intro σ
    by_contra hlt
    have hσ : layoutMimWidth G σ ≤ k := by omega
    have hpart : ∀ r : Fin 3, ∃ (idx : ℕ) (a b : Fin k → V),
        (∀ t, a t ∈ C r ∧ b t ∈ C r ∧ a t ∈ prefixSet σ idx ∧ b t ∉ prefixSet σ idx ∧
          G.Adj (a t) (b t)) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → a t₁ ≠ a t₂ ∧ b t₁ ≠ b t₂ ∧ ¬ G.Adj (a t₁) (b t₂)) := by
      intro r
      obtain ⟨τ, hpref, -⟩ := exists_induced_layout_le (Embedding.induce (G := G) (C r)) σ
      have hkr : k ≤ layoutMimWidth (G.induce (C r)) τ :=
        (hlmw r).trans (linearMimWidth_le_layoutMimWidth _ τ)
      obtain ⟨i, -, -, hi⟩ := (le_layoutMimWidth_iff_of_pos hkpos).mp hkr
      obtain ⟨j, hj⟩ := hpref i
      obtain ⟨a', b', hab', hsep'⟩ := le_mim_cutGraph_iff.mp hi
      refine ⟨j, fun t ↦ (a' t).1, fun t ↦ (b' t).1, fun t ↦ ?_, fun t₁ t₂ hne ↦ ?_⟩
      · have ht := hab' t
        exact ⟨(a' t).2, (b' t).2, (hj (a' t)).mp ht.1, fun h ↦ ht.2.1 ((hj (b' t)).mpr h), ht.2.2⟩
      · have ht := hsep' t₁ t₂ hne
        exact ⟨fun h ↦ ht.1 (Subtype.ext h), fun h ↦ ht.2.1 (Subtype.ext h), ht.2.2⟩
    let idx : Fin 3 → ℕ := fun r ↦ (hpart r).choose
    let a : Fin 3 → Fin k → V := fun r ↦ (hpart r).choose_spec.choose
    let b : Fin 3 → Fin k → V := fun r ↦ (hpart r).choose_spec.choose_spec.choose
    have hpart_ab : ∀ r t,
        a r t ∈ C r ∧ b r t ∈ C r ∧ a r t ∈ prefixSet σ (idx r) ∧
        b r t ∉ prefixSet σ (idx r) ∧ G.Adj (a r t) (b r t) :=
      fun r ↦ (hpart r).choose_spec.choose_spec.choose_spec.1
    have hpart_sep : ∀ r t₁ t₂, t₁ ≠ t₂ →
        a r t₁ ≠ a r t₂ ∧ b r t₁ ≠ b r t₂ ∧ ¬ G.Adj (a r t₁) (b r t₂) :=
      fun r ↦ (hpart r).choose_spec.choose_spec.choose_spec.2
    have hone_side : ∀ r s : Fin 3, r ≠ s →
        (∀ x ∈ C s, x ∈ prefixSet σ (idx r)) ∨ (∀ x ∈ C s, x ∉ prefixSet σ (idx r)) := by
      intro r s hrs
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨v, hvC, hvOut⟩, ⟨u, huC, huIn⟩⟩ := hboth
      obtain ⟨q⟩ := hconn s ⟨u, huC⟩ ⟨v, hvC⟩
      let Ssub : Set (C s) := {w : C s | w.1 ∈ prefixSet σ (idx r)}
      obtain ⟨x, y, -, -, hxy, hxIn, hyOut⟩ :=
        walk_exists_crossing_edge (S := Ssub) q huIn hvOut
      have hdist_rs := two_le_edist_between_iff.mp (hdist r s hrs)
      have hge : k + 1 ≤ mim (cutGraph G (prefixSet σ (idx r))) :=
        succ_le_mim_cutGraph_of_augment
          (fun t ↦ ⟨(hpart_ab r t).2.2.1, (hpart_ab r t).2.2.2.1, (hpart_ab r t).2.2.2.2⟩)
          (hpart_sep r) hxIn hyOut hxy fun t ↦
            ⟨fun h ↦ Set.disjoint_left.mp hdist_rs.1 (hpart_ab r t).1 (h ▸ x.2),
             fun h ↦ Set.disjoint_left.mp hdist_rs.1 (hpart_ab r t).2.1 (h ▸ y.2),
             fun hadj ↦ hdist_rs.2 _ (hpart_ab r t).2.1 _ x.2 hadj.symm,
             fun hadj ↦ hdist_rs.2 _ (hpart_ab r t).1 _ y.2 hadj⟩
      have hle := (mim_cutGraph_prefixSet_le_layoutMimWidth G σ (idx r)).trans hσ
      omega
    let t0 : Fin k := ⟨0, hkpos⟩
    have hidx_inj : Function.Injective idx := by
      intro r s heq
      by_contra hrs
      rcases hone_side r s hrs with hallIn | hallOut
      · exact (hpart_ab s t0).2.2.2.1 (heq ▸ hallIn (b s t0) (hpart_ab s t0).2.1)
      · exact hallOut (a s t0) (hpart_ab s t0).1 (heq ▸ (hpart_ab s t0).2.2.1)
    have hord : ∃ i m j : Fin 3, i ≠ j ∧ m ≠ i ∧ m ≠ j ∧ idx i < idx m ∧ idx m < idx j := by
      have h01 : idx 0 ≠ idx 1 := fun h ↦ absurd (hidx_inj h) (by decide)
      have h02 : idx 0 ≠ idx 2 := fun h ↦ absurd (hidx_inj h) (by decide)
      have h12 : idx 1 ≠ idx 2 := fun h ↦ absurd (hidx_inj h) (by decide)
      by_cases c01 : idx 0 < idx 1
      · by_cases c12 : idx 1 < idx 2
        · exact ⟨0, 1, 2, by decide, by decide, by decide, c01, c12⟩
        · by_cases c02 : idx 0 < idx 2
          · exact ⟨0, 2, 1, by decide, by decide, by decide, c02, by omega⟩
          · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, c01⟩
      · by_cases c02 : idx 0 < idx 2
        · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, c02⟩
        · by_cases c12 : idx 1 < idx 2
          · exact ⟨1, 2, 0, by decide, by decide, by decide, c12, by omega⟩
          · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩
    obtain ⟨i, m, j, hij, hmi, hmj, him, hmj_lt⟩ := hord
    have hCi_left : ∀ x ∈ C i, x ∈ prefixSet σ (idx m) := by
      rcases hone_side m i hmi with hallIn | hallOut
      · exact hallIn
      · have hmem : a i t0 ∈ prefixSet σ (idx m) :=
          prefixSet_mono σ (le_of_lt him) (hpart_ab i t0).2.2.1
        exact (hallOut (a i t0) (hpart_ab i t0).1 hmem).elim
    have hCj_right : ∀ x ∈ C j, x ∉ prefixSet σ (idx m) := by
      rcases hone_side m j hmj with hallIn | hallOut
      · have hmem : b j t0 ∈ prefixSet σ (idx m) := hallIn (b j t0) (hpart_ab j t0).2.1
        have hnot : b j t0 ∉ prefixSet σ (idx j) := (hpart_ab j t0).2.2.2.1
        exact (hnot (prefixSet_mono σ (le_of_lt hmj_lt) hmem)).elim
      · exact hallOut
    obtain ⟨u, hu, v, hv, p, hp⟩ := hpath i j m hij hmi hmj
    obtain ⟨x, y, hxSup, hySup, hxy, hxIn, hyOut⟩ :=
      walk_exists_crossing_edge p (hCi_left u hu) (hCj_right v hv)
    have hxNotN := notMem_closedNeighborSetOfSet_iff.mp (hp x hxSup)
    have hyNotN := notMem_closedNeighborSetOfSet_iff.mp (hp y hySup)
    have hge : k + 1 ≤ mim (cutGraph G (prefixSet σ (idx m))) :=
      succ_le_mim_cutGraph_of_augment
        (fun t ↦ ⟨(hpart_ab m t).2.2.1, (hpart_ab m t).2.2.2.1, (hpart_ab m t).2.2.2.2⟩)
        (hpart_sep m) hxIn hyOut hxy fun t ↦
          ⟨fun h ↦ hxNotN.1 (h ▸ (hpart_ab m t).1),
           fun h ↦ hyNotN.1 (h ▸ (hpart_ab m t).2.1),
           fun hadj ↦ hxNotN.2 _ (hpart_ab m t).2.1 hadj.symm,
           fun hadj ↦ hyNotN.2 _ (hpart_ab m t).1 hadj⟩
    have hle := (mim_cutGraph_prefixSet_le_layoutMimWidth G σ (idx m)).trans hσ
    omega

/-- **Lemma 3** (`\label{threeparts}`, `main.tex:105-116`) stated explicitly for three subgraphs
`C₁, C₂, C₃` with `k = min (lmw C₁) (min (lmw C₂) (lmw C₃))`. -/
theorem lemma3_three_parts [Finite V] {G : SimpleGraph V} {C₁ C₂ C₃ : Set V}
    (hconn₁ : (G.induce C₁).Connected) (hconn₂ : (G.induce C₂).Connected)
    (hconn₃ : (G.induce C₃).Connected)
    (hdist₁₂ : ∀ u ∈ C₁, ∀ v ∈ C₂, (2 : ℕ∞) ≤ G.edist u v)
    (hdist₁₃ : ∀ u ∈ C₁, ∀ v ∈ C₃, (2 : ℕ∞) ≤ G.edist u v)
    (hdist₂₃ : ∀ u ∈ C₂, ∀ v ∈ C₃, (2 : ℕ∞) ≤ G.edist u v)
    (hpath₁₂ : ∃ u ∈ C₁, ∃ v ∈ C₂, ∃ p : G.Walk u v,
      ∀ w ∈ p.support, w ∉ closedNeighborSetOfSet G C₃)
    (hpath₁₃ : ∃ u ∈ C₁, ∃ v ∈ C₃, ∃ p : G.Walk u v,
      ∀ w ∈ p.support, w ∉ closedNeighborSetOfSet G C₂)
    (hpath₂₃ : ∃ u ∈ C₂, ∃ v ∈ C₃, ∃ p : G.Walk u v,
      ∀ w ∈ p.support, w ∉ closedNeighborSetOfSet G C₁) :
    min (linearMimWidth (G.induce C₁))
      (min (linearMimWidth (G.induce C₂)) (linearMimWidth (G.induce C₃))) <
        linearMimWidth G := by
  let C : Fin 3 → Set V := fun i ↦
    match i with
    | ⟨0, _⟩ => C₁
    | ⟨1, _⟩ => C₂
    | ⟨2, _⟩ => C₃
  refine linearMimWidth_gt_of_three_parts (C := C) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hconn₁
    · exact hconn₂
    · exact hconn₃
  · intro i j hij u hu v hv
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdist₁₂ u hu v hv
    · exact hdist₁₃ u hu v hv
    · rw [G.edist_comm]; exact hdist₁₂ v hv u hu
    · exact (hij rfl).elim
    · exact hdist₂₃ u hu v hv
    · rw [G.edist_comm]; exact hdist₁₃ v hv u hu
    · rw [G.edist_comm]; exact hdist₂₃ v hv u hu
    · exact (hij rfl).elim
  · intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · intro i j m hij hmi hmj
    fin_cases i <;> fin_cases j <;> fin_cases m
    all_goals try exact (hij rfl).elim
    all_goals try exact (hmi rfl).elim
    all_goals try exact (hmj rfl).elim
    · exact hpath₁₂
    · exact hpath₁₃
    · obtain ⟨u, hu, v, hv, p, hp⟩ := hpath₁₂
      exact ⟨v, hv, u, hu, p.reverse, fun w hw ↦ hp w (by simpa using hw)⟩
    · exact hpath₂₃
    · obtain ⟨u, hu, v, hv, p, hp⟩ := hpath₁₃
      exact ⟨v, hv, u, hu, p.reverse, fun w hw ↦ hp w (by simpa using hw)⟩
    · obtain ⟨u, hu, v, hv, p, hp⟩ := hpath₂₃
      exact ⟨v, hv, u, hu, p.reverse, fun w hw ↦ hp w (by simpa using hw)⟩

end Lemma3

/-! ### 3. Lemma 4 (Graph Powers Double MIM-width at Most, `main.tex:120-127`) -/

section Lemma4

variable {V : Type*}

/-- Cut-level form of Jaffke–Kwon–Telle (2019, Theorem 5): for any cut `(S, Sᶜ)` of a finite graph
`G` and any power `m : ℕ`, `mim(G^m[S, Sᶜ]) ≤ 2 * mim(G[S, Sᶜ])`. -/
theorem mim_cutGraph_graphPower_le_two_mul [Finite V] (G : SimpleGraph V) (S : Set V) (m : ℕ) :
    mim (cutGraph (graphPower G m) S) ≤ 2 * mim (cutGraph G S) := by
  classical
  set t := mim (cutGraph (graphPower G m) S)
  obtain ⟨a, b, hab, hsep⟩ := le_mim_cutGraph_iff.mp (le_refl t)
  have hcross : ∀ i : Fin t, ∃ xy : V × V,
      xy.1 ∈ S ∧ xy.2 ∉ S ∧ G.Adj xy.1 xy.2 ∧
      G.edist (a i) xy.1 + 1 + G.edist xy.2 (b i) ≤ m := by
    intro i
    have hle : G.edist (a i) (b i) ≤ m := (graphPower_adj_iff.mp (hab i).2.2).2
    have htop : G.edist (a i) (b i) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top htop
    obtain ⟨x, y, hx, hy, hxy, hdist⟩ := walk_exists_crossing_edge_edist p (hab i).1 (hab i).2.1
    exact ⟨(x, y), hx, hy, hxy, hdist.trans (hp.symm ▸ hle)⟩
  let x : Fin t → V := fun i ↦ (hcross i).choose.1
  let y : Fin t → V := fun i ↦ (hcross i).choose.2
  have hxS : ∀ i, x i ∈ S := fun i ↦ (hcross i).choose_spec.1
  have hyS : ∀ i, y i ∉ S := fun i ↦ (hcross i).choose_spec.2.1
  have hxyAdj : ∀ i, G.Adj (x i) (y i) := fun i ↦ (hcross i).choose_spec.2.2.1
  have hdist_le : ∀ i, G.edist (a i) (x i) + 1 + G.edist (y i) (b i) ≤ m :=
    fun i ↦ (hcross i).choose_spec.2.2.2
  let dA : Fin t → ℕ := fun i ↦ (G.edist (a i) (x i)).toNat
  let dB : Fin t → ℕ := fun i ↦ (G.edist (y i) (b i)).toNat
  have hdA_eq : ∀ i, G.edist (a i) (x i) = (dA i : ℕ∞) := fun i ↦ by
    have htop : G.edist (a i) (x i) ≠ ⊤ := by
      intro h
      have hle := hdist_le i
      rw [h, top_add, top_add] at hle
      exact ENat.natCast_ne_top m (top_unique hle)
    exact (ENat.natCast_toNat htop).symm
  have hdB_eq : ∀ i, G.edist (y i) (b i) = (dB i : ℕ∞) := fun i ↦ by
    have htop : G.edist (y i) (b i) ≠ ⊤ := by
      intro h
      have hle := hdist_le i
      rw [h, add_top] at hle
      exact ENat.natCast_ne_top m (top_unique hle)
    exact (ENat.natCast_toNat htop).symm
  have hsum_le : ∀ i, dA i + 1 + dB i ≤ m := fun i ↦ by
    have hle := hdist_le i
    rw [hdA_eq i, hdB_eq i] at hle
    exact_mod_cast hle
  have hnot_edist : ∀ p q : Fin t, p ≠ q → ¬ G.edist (a p) (b q) ≤ m := by
    intro p q hpq hle
    have hne : a p ≠ b q := fun h ↦ (hab q).2.1 (h ▸ (hab p).1)
    exact (hsep p q hpq).2.2 (graphPower_adj_iff.mpr ⟨hne, hle⟩)
  have hparity : ∀ i j : Fin t, i ≠ j → dA i % 2 = dA j % 2 →
      x i ≠ x j ∧ y i ≠ y j ∧ ¬ G.Adj (x i) (y j) := by
    intro i j hij hmod
    have hstep : ∀ p q : Fin t, p ≠ q → dA p ≤ dA q →
        x p ≠ x q ∧ y p ≠ y q ∧ ¬ G.Adj (x p) (y q) := by
      intro p q hpq hdle
      have hbound : dA p + 1 + dB q ≤ m := by have := hsum_le q; omega
      refine ⟨fun hxeq ↦ hnot_edist p q hpq ?_, fun hyeq ↦ hnot_edist p q hpq ?_,
        fun hadj ↦ hnot_edist p q hpq ?_⟩
      · calc
          G.edist (a p) (b q)
              ≤ G.edist (a p) (x p) + (G.edist (x q) (y q) + G.edist (y q) (b q)) := by
                rw [← hxeq]
                exact G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
          _ = (dA p : ℕ∞) + 1 + (dB q : ℕ∞) := by
                rw [hdA_eq p, G.edist_eq_one_iff_adj.mpr (hxyAdj q), hdB_eq q, add_assoc]
          _ ≤ m := by exact_mod_cast hbound
      · calc
          G.edist (a p) (b q)
              ≤ G.edist (a p) (x p) + (G.edist (x p) (y p) + G.edist (y q) (b q)) := by
                rw [← hyeq]
                exact G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
          _ = (dA p : ℕ∞) + 1 + (dB q : ℕ∞) := by
                rw [hdA_eq p, G.edist_eq_one_iff_adj.mpr (hxyAdj p), hdB_eq q, add_assoc]
          _ ≤ m := by exact_mod_cast hbound
      · calc
          G.edist (a p) (b q)
              ≤ G.edist (a p) (x p) + (G.edist (x p) (y q) + G.edist (y q) (b q)) :=
                G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
          _ = (dA p : ℕ∞) + 1 + (dB q : ℕ∞) := by
                rw [hdA_eq p, G.edist_eq_one_iff_adj.mpr hadj, hdB_eq q, add_assoc]
          _ ≤ m := by exact_mod_cast hbound
    rcases le_or_gt (dA i) (dA j) with hle | hlt
    · exact hstep i j hij hle
    · have hji := hstep j i hij.symm (le_of_lt hlt)
      refine ⟨hji.1.symm, hji.2.1.symm, fun hadj ↦ hnot_edist j i hij.symm ?_⟩
      have hgap : dA j + 2 ≤ dA i := by omega
      have hbound : dA j + 3 + dB i ≤ m := by have := hsum_le i; omega
      calc
        G.edist (a j) (b i)
            ≤ G.edist (a j) (x j) +
                (G.edist (x j) (y j) +
                  (G.edist (y j) (x i) +
                    (G.edist (x i) (y i) + G.edist (y i) (b i)))) := by
              refine G.edist_triangle.trans (add_le_add_right ?_ _)
              refine G.edist_triangle.trans (add_le_add_right ?_ _)
              refine G.edist_triangle.trans (add_le_add_right ?_ _)
              exact G.edist_triangle
        _ = (dA j : ℕ∞) + (1 + (1 + (1 + (dB i : ℕ∞)))) := by
              rw [hdA_eq j, G.edist_eq_one_iff_adj.mpr (hxyAdj j),
                G.edist_eq_one_iff_adj.mpr hadj.symm,
                G.edist_eq_one_iff_adj.mpr (hxyAdj i), hdB_eq i]
        _ = ((dA j + 3 + dB i : ℕ) : ℕ∞) := by
              have h3 : (3 : ℕ∞) = 1 + 1 + 1 := rfl
              push_cast
              rw [h3]
              ac_rfl
        _ ≤ m := Nat.cast_le.mpr hbound
  have hclass_le : ∀ r : ℕ, (Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = r)).card ≤
      mim (cutGraph G S) := by
    intro r
    let I : Finset (Fin t) := Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = r)
    rw [le_mim_cutGraph_iff]
    let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    refine ⟨fun u ↦ x (e u).1, fun u ↦ y (e u).1,
      fun u ↦ ⟨hxS (e u).1, hyS (e u).1, hxyAdj (e u).1⟩, fun u v huv ↦ ?_⟩
    have hne : (e u).1 ≠ (e v).1 := fun h ↦ huv (e.injective (Subtype.ext h))
    have hmu : dA (e u).1 % 2 = r := (Finset.mem_filter.mp (e u).2).2
    have hmv : dA (e v).1 % 2 = r := (Finset.mem_filter.mp (e v).2).2
    exact hparity (e u).1 (e v).1 hne (hmu.trans hmv.symm)
  have hpart_card :
      (Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = 0)).card +
      (Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = 1)).card = t := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = 0))
        (Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = 1)) := by
      rw [Finset.disjoint_filter]
      intro i _ h0 h1
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = 0)) ∪
        (Finset.univ.filter (fun i : Fin t ↦ dA i % 2 = 1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have h0 := hclass_le 0
  have h1 := hclass_le 1
  omega

/-- **Lemma 4, layout bound** (`main.tex:120-124`): for any layout `σ` of `G` and any power `m`,
`layoutMimWidth (graphPower G m) σ ≤ 2 * layoutMimWidth G σ`. -/
theorem layoutMimWidth_graphPower_le_two_mul [Finite V] (G : SimpleGraph V)
    (σ : LinearLayout V) (m : ℕ) :
    layoutMimWidth (graphPower G m) σ ≤ 2 * layoutMimWidth G σ := by
  rw [layoutMimWidth_le_iff]
  intro i
  exact (mim_cutGraph_graphPower_le_two_mul G (prefixSet σ i) m).trans
    (Nat.mul_le_mul_left 2 (mim_cutGraph_prefixSet_le_layoutMimWidth G σ i))

/-- **Lemma 4, linear MIM-width bound** (`main.tex:120-124`): for any finite graph `G` and any
power `m`, `linearMimWidth (graphPower G m) ≤ 2 * linearMimWidth G`. -/
theorem linearMimWidth_graphPower_le_two_mul [Finite V] (G : SimpleGraph V) (m : ℕ) :
    linearMimWidth (graphPower G m) ≤ 2 * linearMimWidth G := by
  obtain ⟨σ, hσ⟩ := exists_optimal_layout G
  exact (linearMimWidth_le_layoutMimWidth (graphPower G m) σ).trans
    ((layoutMimWidth_graphPower_le_two_mul G σ m).trans (by rw [hσ]))

end Lemma4

end Papers.arxiv_2310_15754
