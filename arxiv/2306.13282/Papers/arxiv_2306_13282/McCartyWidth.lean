module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13282.MainTheorem
public import Papers.arxiv_2306_13282.Metric

/-!
# McCarty's Conjecture: Outer Diameter-Width and McCarty-Width

This module formalizes Section 6
of Eli Berger and Paul Seymour's *Bounded-diameter tree-decompositions* (`arXiv:2306.13282v1`),
establishing the quantitative equivalence between outer diameter-width $\mathrm{odw}(G)$ and
McCarty-width $\mathrm{mcw}(G)$:
$$(\mathrm{odw}(G) - 3) / 6 \le \mathrm{mcw}(G) \le \mathrm{odw}(G).$$
All declarations live in `namespace Papers.arxiv_2306_13282`:

1. **Upper bound $\mathrm{mcw}(G) \le \mathrm{odw}(G)$ (`main.tex:731–735`)**:
   - `HasOuterDiameterWidthLe.hasMcCartyWidthLe`: any tree decomposition `(T, X)`
     of outer diameter at most `d` witnesses `HasMcCartyWidthLe G d` via the tree median
     `hTD.isTree.median` and path interception `exists_mem_bag_of_walk_of_mem_path`, holding
     unconditionally for all (possibly disconnected or empty-bag) simple graphs `G`.
   - `mcw_le_odw`: `mcw G ≤ G.odw` in `ℕ∞`.
2. **Lower bound $\mathrm{glc}(G) \le 6\,\mathrm{mcw}(G) + 2$ and
   $\mathrm{odw}(G) - 3 \le 6\,\mathrm{mcw}(G)$ (`main.tex:737–753`)**:
   - `glc_le_six_mul_mcw_add_two_of_hasMcCartyWidthLe` and
     `glc_le_six_mul_mcw_add_two`: any geodesic loaded cycle `(C, F)` with
     `6 * k + 3 ≤ F.card` splits into three edge-disjoint walks each carrying at least
     `2 * k + 1` edges of `F`, contradicting `HasMcCartyWidthLe G k` via geodesic load bounds on
     the three complementary arcs between the separator hitting points.
   - `odw_le_six_mul_mcw_add_three` and `odw_sub_three_le_six_mul_mcw`:
     combining `odw_le_glc_add_one` with `glc_le_six_mul_mcw_add_two`.
3. **Full `\label{mccarty}` and `\label{mccarty0}` equivalence**:
   - `odw_sub_three_le_six_mul_mcw_and_mcw_le_odw`,
     `odw_le_six_mul_mcw_add_three_and_mcw_le_odw`, and
     `odw_ne_top_iff_mcw_ne_top`.
4. **Concrete `[Nontrivial]` witnesses**:
   - `pathGraph_three_mcw_eq_zero`, `top_fin_three_mcw_eq_one`, and
     `cycleGraph_four_mcw_witness`.

## Main declarations (in `Papers.arxiv_2306_13282`)

- `HasOuterDiameterWidthLe.hasMcCartyWidthLe`, `mcw_le_odw`
- `glc_le_six_mul_mcw_add_two_of_hasMcCartyWidthLe`,
  `glc_le_six_mul_mcw_add_two`, `odw_le_six_mul_mcw_add_three`,
  `odw_sub_three_le_six_mul_mcw`
- `odw_sub_three_le_six_mul_mcw_and_mcw_le_odw`,
  `odw_le_six_mul_mcw_add_three_and_mcw_le_odw`,
  `odw_ne_top_iff_mcw_ne_top`
- `pathGraph_three_mcw_eq_zero`, `top_fin_three_mcw_eq_one`,
  `cycleGraph_four_mcw_witness`

## Source correspondence

- `main.tex` (Section 1, lines 258–260 `\label{mccarty0}`;
  Section 6, lines 727–753 `\label{mccarty}`):
  `HasOuterDiameterWidthLe.hasMcCartyWidthLe`, `mcw_le_odw`,
  `glc_le_six_mul_mcw_add_two_of_hasMcCartyWidthLe`,
  `glc_le_six_mul_mcw_add_two`, `odw_le_six_mul_mcw_add_three`,
  `odw_sub_three_le_six_mul_mcw`,
  `odw_sub_three_le_six_mul_mcw_and_mcw_le_odw`,
  `odw_le_six_mul_mcw_add_three_and_mcw_le_odw`,
  `odw_ne_top_iff_mcw_ne_top`.

## Formalization notes

- In `main.tex` (line 750), the proof of `\label{mccarty}` writes
  `"$P_u, P_v, P_u$"` instead of `"$P_u, P_v, P_w$"`.
-/

public section

universe u

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. Upper Bound `mcw ≤ odw` (`main.tex:731–735`) -/

section McwLeOdw

/-- Any simple graph `G` with outer diameter-width at most `(d : ℕ∞)` satisfies
`G.HasMcCartyWidthLe d` (`main.tex:731–735`). Works unconditionally for all graphs `G` without
requiring connectedness. -/
theorem HasOuterDiameterWidthLe.hasMcCartyWidthLe {V : Type u} {G : SimpleGraph V} {d : ℕ}
    (h : G.HasOuterDiameterWidthLe (d : ℕ∞)) : HasMcCartyWidthLe G d := by
  obtain ⟨I, T, X, hTD, hd⟩ := hasOuterDiameterWidthLe_iff.mp h
  rw [hasMcCartyWidthLe_iff]
  intro u v w _ _ _
  obtain ⟨t₁, ht₁⟩ := hTD.exists_mem_of_vertex u
  obtain ⟨t₂, ht₂⟩ := hTD.exists_mem_of_vertex v
  obtain ⟨t₃, ht₃⟩ := hTD.exists_mem_of_vertex w
  let t : I := hTD.isTree.median t₁ t₂ t₃
  have ht₁₂ : t ∈ (hTD.isTree.uniquePath t₁ t₂).support :=
    hTD.isTree.median_mem_uniquePath_left t₁ t₂ t₃
  have ht₂₃ : t ∈ (hTD.isTree.uniquePath t₂ t₃).support :=
    hTD.isTree.median_mem_uniquePath_mid t₁ t₂ t₃
  have ht₁₃ : t ∈ (hTD.isTree.uniquePath t₁ t₃).support :=
    hTD.isTree.median_mem_uniquePath_right t₁ t₂ t₃
  by_cases hne : (X t).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hsep : ∀ {r s : I}, t ∈ (hTD.isTree.uniquePath r s).support →
        ∀ {a b : V}, a ∈ X r → b ∈ X s → SeparatesInCompl G (G.metricBall x d) a b := by
      intro r s htrs a b ha hb
      rw [separatesInCompl_iff]
      intro p
      obtain ⟨z, hzp, hzt⟩ := hTD.exists_mem_bag_of_walk_of_mem_path htrs ha hb p
      exact ⟨z, hzp, mem_metricBall_iff.mpr ((outerDiameter_le_iff.mp hd) t x hx z hzt)⟩
    exact ⟨x, hsep ht₁₂ ht₁ ht₂, hsep ht₁₃ ht₁ ht₃, hsep ht₂₃ ht₂ ht₃⟩
  · have hsep_empty : ∀ {r s : I}, t ∈ (hTD.isTree.uniquePath r s).support →
        ∀ {a b : V}, a ∈ X r → b ∈ X s → SeparatesInCompl G (G.metricBall u d) a b := by
      intro r s htrs a b ha hb
      rw [separatesInCompl_iff]
      intro p
      obtain ⟨z, _, hzt⟩ := hTD.exists_mem_bag_of_walk_of_mem_path htrs ha hb p
      exact (hne ⟨z, hzt⟩).elim
    exact ⟨u, hsep_empty ht₁₂ ht₁ ht₂, hsep_empty ht₁₃ ht₁ ht₃, hsep_empty ht₂₃ ht₂ ht₃⟩

/-- Upper-bound half of `\label{mccarty}` and `\label{mccarty0}`: `mcw G ≤ G.odw` for every
simple graph `G`. -/
theorem mcw_le_odw {V : Type u} (G : SimpleGraph V) : mcw G ≤ G.odw := by
  cases hodw : G.odw with
  | top => exact le_top
  | coe d =>
    rw [mcw_le_natCast_iff]
    exact HasOuterDiameterWidthLe.hasMcCartyWidthLe (odw_le_iff.mp hodw.le)

end McwLeOdw

/-! ### 2. Lower Bound `glc ≤ 6 * mcw + 2` and `odw - 3 ≤ 6 * mcw` (`main.tex:737–753`) -/

section GlcAndOdwBounds

private lemma exists_split_walk_countP {V : Type*} {G : SimpleGraph V}
    (p : Sym2 V → Bool) {a b : V} (P : G.Walk a b) {t : ℕ}
    (ht1 : 1 ≤ t) (htP : t ≤ P.edges.countP p) :
    ∃ (x : V) (P₁ : G.Walk a x) (P₂ : G.Walk x b),
      P₁.append P₂ = P ∧ P₁.edges.countP p = t := by
  induction P generalizing t with
  | nil =>
    simp at htP
    omega
  | @cons a c b hadj Q ih =>
    rw [Walk.edges_cons, List.countP_cons] at htP
    by_cases hp : p s(a, c) = true
    · simp only [hp, ↓reduceIte] at htP
      by_cases ht_eq : t = 1
      · subst ht_eq
        refine ⟨c, Walk.cons hadj .nil, Q, ?_, ?_⟩
        · simp [Walk.cons_append]
        · simp [Walk.edges_cons, hp]
      · have ht1' : 1 ≤ t - 1 := by omega
        have htQ : t - 1 ≤ Q.edges.countP p := by omega
        obtain ⟨x, P₁, P₂, hPQ, hcnt⟩ := ih ht1' htQ
        refine ⟨x, Walk.cons hadj P₁, P₂, ?_, ?_⟩
        · rw [Walk.cons_append, hPQ]
        · rw [Walk.edges_cons, List.countP_cons]
          simp [hp, hcnt]
          omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at htP
      obtain ⟨x, P₁, P₂, hPQ, hcnt⟩ := ih ht1 htP
      refine ⟨x, Walk.cons hadj P₁, P₂, ?_, ?_⟩
      · rw [Walk.cons_append, hPQ]
      · rw [Walk.edges_cons, List.countP_cons]
        simp [hp, hcnt]

private lemma ncard_edges_inter_eq_countP {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {a b : V} {A : G.Walk a b} (hA : A.edges.Nodup) (F : Finset (Sym2 V)) :
    ({e : Sym2 V | e ∈ A.edges} ∩ (F : Set (Sym2 V))).ncard =
      A.edges.countP (fun e ↦ decide (e ∈ F)) := by
  have heq : {e : Sym2 V | e ∈ A.edges} ∩ (F : Set (Sym2 V)) =
      ((A.edges.filter (fun e ↦ decide (e ∈ F))).toFinset : Set (Sym2 V)) := by
    ext e
    simp [and_comm]
  rw [heq, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (hA.filter _), List.countP_eq_length_filter]

private lemma isCycle_append_comm {V : Type*} {G : SimpleGraph V} {u v : V}
    {A : G.Walk u v} {B : G.Walk v u} (h : (A.append B).IsCycle) :
    (B.append A).IsCycle := by
  have hperm : List.Perm (B.append A).edges (A.append B).edges := by
    rw [Walk.edges_append, Walk.edges_append]
    exact List.perm_append_comm
  have htrail : (B.append A).IsTrail :=
    (Walk.isTrail_def _).mpr (hperm.nodup_iff.mpr h.isTrail.edges_nodup)
  have hne : B.append A ≠ Walk.nil := by
    intro hnil
    have hlen : (B.append A).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_append, add_comm, ← Walk.length_append] at hlen
    exact h.not_nil (Walk.length_eq_zero_iff.mp hlen)
  have hnodup : (B.append A).support.tail.Nodup := by
    rw [Walk.tail_support_append]
    have hperm_supp : List.Perm (B.support.tail ++ A.support.tail)
        (A.support.tail ++ B.support.tail) := List.perm_append_comm
    rw [hperm_supp.nodup_iff, ← Walk.tail_support_append]
    exact h.support_nodup
  exact (Walk.isCycle_def _).mpr ⟨htrail, hne, hnodup⟩

private lemma ofWalk_append_comm {V : Type*} {G : SimpleGraph V} {u v : V}
    {A : G.Walk u v} {B : G.Walk v u}
    (hAB : (A.append B).IsCycle) (hBA : (B.append A).IsCycle) :
    SimpleCycle.ofWalk (B.append A) hBA = SimpleCycle.ofWalk (A.append B) hAB := by
  ext e
  simp [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, or_comm]

private lemma ncard_inter_append_le_two_mul {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : SimpleCycle G} {F : Finset (Sym2 V)}
    {k : ℕ} {u v w : V} {A₁ : G.Walk u v} {A₂ : G.Walk v w} {A₃ : G.Walk w u}
    (hW : (A₁.append (A₂.append A₃)).IsCycle)
    (hC : SimpleCycle.ofWalk (A₁.append (A₂.append A₃)) hW = C)
    (h3 : ¬ A₃.Nil)
    (hA3_load : 2 * k + 1 ≤ ({e : Sym2 V | e ∈ A₃.edges} ∩ (F : Set (Sym2 V))).ncard)
    {c₁ c₂ : V} (hc₁ : c₁ ∈ A₁.support) (hc₂ : c₂ ∈ A₂.support)
    (hdist : loadedCycleDist C F c₁ c₂ ≤ 2 * k) :
    ({e : Sym2 V | e ∈ ((A₁.dropUntil c₁ hc₁).append (A₂.takeUntil c₂ hc₂)).edges} ∩
      (F : Set (Sym2 V))).ncard ≤ 2 * k := by
  let A₁L : G.Walk u c₁ := A₁.takeUntil c₁ hc₁
  let A₁R : G.Walk c₁ v := A₁.dropUntil c₁ hc₁
  let A₂L : G.Walk v c₂ := A₂.takeUntil c₂ hc₂
  let A₂R : G.Walk c₂ w := A₂.dropUntil c₂ hc₂
  let P : G.Walk c₁ c₂ := A₁R.append A₂L
  let Q_rev : G.Walk c₂ c₁ := (A₂R.append A₃).append A₁L
  by_cases hc₁₂ : c₁ = c₂
  · subst hc₁₂
    have hW_assoc : ((A₁.append A₂).append A₃).IsCycle := by
      rwa [← Walk.append_assoc]
    have hA12_path : (A₁.append A₂).IsPath := hW_assoc.isPath_of_append_left h3
    have hA12_eq : A₁.append A₂ = (A₁L.append P).append A₂R := by
      calc A₁.append A₂
          = (A₁L.append A₁R).append (A₂L.append A₂R) := by
            rw [A₁.take_spec hc₁, A₂.take_spec hc₂]
        _ = (A₁L.append (A₁R.append A₂L)).append A₂R := by
            simp only [Walk.append_assoc]
    have hP_sub : P.IsSubwalk (A₁.append A₂) := ⟨A₁L, A₂R, hA12_eq⟩
    have hP_path : P.IsPath := Walk.isPath_of_isSubwalk hP_sub hA12_path
    have hP_nil : P.Nil := Walk.isPath_iff_nil.mp hP_path
    have hP_edges : P.edges = [] := Walk.edges_eq_nil.mpr hP_nil
    change ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard ≤ 2 * k
    simp [hP_edges]
  · have hW_eq : A₁.append (A₂.append A₃) =
        A₁L.append (P.append (A₂R.append A₃)) := by
      calc A₁.append (A₂.append A₃)
          = (A₁L.append A₁R).append ((A₂L.append A₂R).append A₃) := by
            rw [A₁.take_spec hc₁, A₂.take_spec hc₂]
        _ = A₁L.append (A₁R.append ((A₂L.append A₂R).append A₃)) :=
            (Walk.append_assoc _ _ _).symm
        _ = A₁L.append (A₁R.append (A₂L.append (A₂R.append A₃))) := by
            rw [← Walk.append_assoc A₂L A₂R A₃]
        _ = A₁L.append ((A₁R.append A₂L).append (A₂R.append A₃)) := by
            rw [Walk.append_assoc A₁R A₂L (A₂R.append A₃)]
    have hW_split : (A₁L.append (P.append (A₂R.append A₃))).IsCycle := by
      rwa [← hW_eq]
    have hW_rot1 : ((P.append (A₂R.append A₃)).append A₁L).IsCycle :=
      isCycle_append_comm hW_split
    have hPQ_eq : (P.append (A₂R.append A₃)).append A₁L = P.append Q_rev := by
      simp only [Q_rev, Walk.append_assoc]
    have hPQ_cyc : (P.append Q_rev).IsCycle := by
      rwa [← hPQ_eq]
    have hC_PQ : SimpleCycle.ofWalk (P.append Q_rev) hPQ_cyc = C := by
      rw [← hC]
      have h1 : SimpleCycle.ofWalk (P.append Q_rev) hPQ_cyc =
          SimpleCycle.ofWalk ((P.append (A₂R.append A₃)).append A₁L) hW_rot1 := by
        ext e
        simp [SimpleCycle.mem_edges_ofWalk_iff, hPQ_eq]
      have h2 : SimpleCycle.ofWalk ((P.append (A₂R.append A₃)).append A₁L) hW_rot1 =
          SimpleCycle.ofWalk (A₁L.append (P.append (A₂R.append A₃))) hW_split :=
        ofWalk_append_comm hW_split hW_rot1
      have h3' : SimpleCycle.ofWalk (A₁L.append (P.append (A₂R.append A₃))) hW_split =
          SimpleCycle.ofWalk (A₁.append (A₂.append A₃)) hW := by
        ext e
        simp [SimpleCycle.mem_edges_ofWalk_iff, hW_eq]
      exact h1.trans (h2.trans h3')
    have hP_not_nil : ¬ P.Nil := Walk.not_nil_of_ne hc₁₂
    have hQ_not_nil : ¬ Q_rev.Nil := Walk.not_nil_of_ne (Ne.symm hc₁₂)
    have hP_path : P.IsPath := hPQ_cyc.isPath_of_append_left hQ_not_nil
    have hQ_rev_path : Q_rev.IsPath := hPQ_cyc.isPath_of_append_right hP_not_nil
    let Q : G.Walk c₁ c₂ := Q_rev.reverse
    have hQ_path : Q.IsPath := hQ_rev_path.reverse
    have hP_arc : IsCycleArc C P := by
      rw [isCycleArc_iff]
      refine ⟨hP_path, hc₁₂, fun e he ↦ ?_⟩
      rw [← hC_PQ, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append]
      exact Or.inl he
    have hQ_arc : IsCycleArc C Q := by
      rw [isCycleArc_iff]
      refine ⟨hQ_path, hc₁₂, fun e he ↦ ?_⟩
      rw [← hC_PQ, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append]
      exact Or.inr (by simpa [Q] using he)
    obtain ⟨Q', hQ'_arc, _, _, _, _, _, huniq⟩ := hP_arc.exists_compl
    have hPQ_disj : List.Disjoint P.edges Q.edges := by
      have hnd : (P.edges ++ Q_rev.edges).Nodup := by
        rw [← Walk.edges_append]
        exact hPQ_cyc.isTrail.edges_nodup
      intro e heP heQ
      exact (List.nodup_append.mp hnd).2.2 e heP e (by simpa [Q] using heQ) rfl
    have hQ_ne_P : Q ≠ P := by
      intro heq
      have hlen_pos : 0 < P.edges.length := by
        rw [Walk.length_edges]
        exact Walk.not_nil_iff_lt_length.mp hP_not_nil
      have hne_nil : P.edges ≠ [] := List.ne_nil_of_length_pos hlen_pos
      obtain ⟨e, heP⟩ := List.exists_mem_of_ne_nil P.edges hne_nil
      exact hPQ_disj heP (heq ▸ heP)
    have hQ_eq : Q = Q' := (huniq Q hQ_arc).resolve_left hQ_ne_P
    subst hQ_eq
    have hmin := loadedCycleDist_eq_min_of_arcs C F hP_arc hQ'_arc huniq
    have hA3_sub_Q : {e : Sym2 V | e ∈ A₃.edges} ∩ (F : Set (Sym2 V)) ⊆
        {e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V)) := by
      rintro e ⟨heA3, heF⟩
      refine ⟨?_, heF⟩
      simp only [Set.mem_ofPred_eq, Q, Walk.edges_reverse, List.mem_reverse,
        Q_rev, Walk.edges_append, List.mem_append]
      exact Or.inl (Or.inr heA3)
    have hle_Q : ({e : Sym2 V | e ∈ A₃.edges} ∩ (F : Set (Sym2 V))).ncard ≤
        ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard :=
      Set.ncard_le_ncard hA3_sub_Q (F.finite_toSet.subset Set.inter_subset_right)
    change ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard ≤ 2 * k
    omega

private lemma exists_three_split_of_isCycle {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {F : Finset (Sym2 V)} {m : ℕ}
    (hm1 : 1 ≤ m) (hF_sub : F ⊆ C.edges) (hF_ge : 3 * m ≤ F.card) :
    ∃ (u v w : V) (A₁ : G.Walk u v) (A₂ : G.Walk v w) (A₃ : G.Walk w u)
      (hW : (A₁.append (A₂.append A₃)).IsCycle),
      SimpleCycle.ofWalk (A₁.append (A₂.append A₃)) hW = C ∧
      ¬ A₁.Nil ∧ ¬ A₂.Nil ∧ ¬ A₃.Nil ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      m ≤ ({e : Sym2 V | e ∈ A₁.edges} ∩ (F : Set (Sym2 V))).ncard ∧
      m ≤ ({e : Sym2 V | e ∈ A₂.edges} ∩ (F : Set (Sym2 V))).ncard ∧
      m ≤ ({e : Sym2 V | e ∈ A₃.edges} ∩ (F : Set (Sym2 V))).ncard := by
  classical
  obtain ⟨u, W, hW, hC_eq⟩ := C.exists_ofWalk_eq
  let p : Sym2 V → Bool := fun e ↦ decide (e ∈ F)
  have hW_cnt : W.edges.countP p = F.card := by
    rw [← ncard_edges_inter_eq_countP hW.isTrail.edges_nodup F]
    have hsub : (F : Set (Sym2 V)) ⊆ {e : Sym2 V | e ∈ W.edges} := fun e he ↦ by
      rw [Set.mem_ofPred_eq, ← SimpleCycle.mem_edges_ofWalk_iff W hW, hC_eq]
      exact hF_sub (Finset.mem_coe.mp he)
    rw [Set.inter_eq_right.mpr hsub, Set.ncard_coe_finset]
  obtain ⟨v, A₁, R, hWR, hA1_cnt⟩ :=
    exists_split_walk_countP p W hm1 (by omega : m ≤ W.edges.countP p)
  have hR_cnt : R.edges.countP p = W.edges.countP p - m := by
    have hsum : A₁.edges.countP p + R.edges.countP p = W.edges.countP p := by
      rw [← List.countP_append, ← Walk.edges_append, hWR]
    omega
  obtain ⟨w, A₂, A₃, hRA, hA2_cnt⟩ :=
    exists_split_walk_countP p R hm1 (by omega : m ≤ R.edges.countP p)
  have hA3_cnt : m ≤ A₃.edges.countP p := by
    have hsum : A₂.edges.countP p + A₃.edges.countP p = R.edges.countP p := by
      rw [← List.countP_append, ← Walk.edges_append, hRA]
    omega
  have hW_eq : A₁.append (A₂.append A₃) = W := by rw [hRA, hWR]
  have hW_123 : (A₁.append (A₂.append A₃)).IsCycle := by rwa [hW_eq]
  have h1_not_nil : ¬ A₁.Nil := by
    rw [Walk.not_nil_iff_lt_length, ← A₁.length_edges]
    have hle := List.countP_le_length (p := p) (l := A₁.edges)
    omega
  have h2_not_nil : ¬ A₂.Nil := by
    rw [Walk.not_nil_iff_lt_length, ← A₂.length_edges]
    have hle := List.countP_le_length (p := p) (l := A₂.edges)
    omega
  have h3_not_nil : ¬ A₃.Nil := by
    rw [Walk.not_nil_iff_lt_length, ← A₃.length_edges]
    have hle := List.countP_le_length (p := p) (l := A₃.edges)
    omega
  have hnd_supp : (A₁.support.tail ++ A₂.support.tail ++ A₃.support.tail).Nodup := by
    rw [List.append_assoc, ← Walk.tail_support_append, ← Walk.tail_support_append, hW_eq]
    exact hW.support_nodup
  have hv_1 : v ∈ A₁.support.tail := A₁.end_mem_tail_support h1_not_nil
  have hw_2 : w ∈ A₂.support.tail := A₂.end_mem_tail_support h2_not_nil
  have hu_3 : u ∈ A₃.support.tail := A₃.end_mem_tail_support h3_not_nil
  have huv : u ≠ v := fun heq ↦
    (List.disjoint_of_nodup_append hnd_supp) (List.mem_append_left _ (heq ▸ hv_1)) hu_3 |>.elim
  have huw : u ≠ w := fun heq ↦
    (List.disjoint_of_nodup_append hnd_supp) (List.mem_append_right _ (heq ▸ hw_2)) hu_3 |>.elim
  have hvw : v ≠ w := by
    have h12 : (A₁.support.tail ++ A₂.support.tail).Nodup :=
      (List.nodup_append.mp hnd_supp).1
    exact fun heq ↦ (List.disjoint_of_nodup_append h12) (heq ▸ hv_1) hw_2
  have hnd_edges : (A₁.edges ++ A₂.edges ++ A₃.edges).Nodup := by
    rw [List.append_assoc, ← Walk.edges_append, ← Walk.edges_append, hW_eq]
    exact hW.isTrail.edges_nodup
  have hA1_nodup : A₁.edges.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_edges).1).1
  have hA2_nodup : A₂.edges.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_edges).1).2.1
  have hA3_nodup : A₃.edges.Nodup := (List.nodup_append.mp hnd_edges).2.1
  refine ⟨u, v, w, A₁, A₂, A₃, hW_123, ?_, h1_not_nil, h2_not_nil, h3_not_nil, huv, huw, hvw,
    ?_, ?_, ?_⟩
  · simp only [hW_eq, hC_eq]
  · rw [ncard_edges_inter_eq_countP hA1_nodup F]
    exact hA1_cnt.ge
  · rw [ncard_edges_inter_eq_countP hA2_nodup F]
    exact hA2_cnt.ge
  · rw [ncard_edges_inter_eq_countP hA3_nodup F]
    exact hA3_cnt

/-- Key geodesic loaded cycle upper bound in terms of finite McCarty-width (`main.tex:737–751`):
if `HasMcCartyWidthLe G k`, then `glc G ≤ 6 * k + 2`. -/
theorem glc_le_six_mul_mcw_add_two_of_hasMcCartyWidthLe {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : HasMcCartyWidthLe G k) : glc G ≤ ((6 * k + 2 : ℕ) : ℕ∞) := by
  classical
  rw [glc_le_iff]
  intro C F hCF
  by_contra! hF_gt
  have hF_ge : 3 * (2 * k + 1) ≤ F.card := by
    rw [Nat.cast_lt] at hF_gt
    omega
  obtain ⟨u, v, w, A₁, A₂, A₃, hW_123, hC_123, h1_not_nil, h2_not_nil, h3_not_nil,
    huv, huw, hvw, hA1_load, hA2_load, hA3_load⟩ :=
    exists_three_split_of_isCycle (by omega : 1 ≤ 2 * k + 1) hCF.subset_edges hF_ge
  obtain ⟨x, huv_sep, huw_sep, hvw_sep⟩ :=
    (hasMcCartyWidthLe_iff.mp h) u v w huv huw hvw
  obtain ⟨c₁, hc₁_supp, hc₁_ball⟩ := (separatesInCompl_iff.mp huv_sep) A₁
  obtain ⟨c₂, hc₂_supp, hc₂_ball⟩ := (separatesInCompl_iff.mp hvw_sep) A₂
  obtain ⟨c₃, hc₃_supp, hc₃_ball⟩ := (separatesInCompl_iff.mp huw_sep.symm) A₃
  have hW_231 : (A₂.append (A₃.append A₁)).IsCycle := by
    have h1 := isCycle_append_comm hW_123
    rwa [← Walk.append_assoc] at h1
  have hC_231 : SimpleCycle.ofWalk (A₂.append (A₃.append A₁)) hW_231 = C := by
    rw [← hC_123]
    ext e
    simp only [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append]
    tauto
  have hW_312 : (A₃.append (A₁.append A₂)).IsCycle := by
    have h1 := isCycle_append_comm hW_231
    rwa [← Walk.append_assoc] at h1
  have hC_312 : SimpleCycle.ofWalk (A₃.append (A₁.append A₂)) hW_312 = C := by
    rw [← hC_123]
    ext e
    simp only [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append]
    tauto
  have hc₁_verts : c₁ ∈ cycleVerts C := by
    rw [← hC_123, mem_cycleVerts_ofWalk_iff, Walk.mem_support_append_iff]
    exact Or.inl hc₁_supp
  have hc₂_verts : c₂ ∈ cycleVerts C := by
    rw [← hC_123, mem_cycleVerts_ofWalk_iff, Walk.mem_support_append_iff,
      Walk.mem_support_append_iff]
    exact Or.inr (Or.inl hc₂_supp)
  have hc₃_verts : c₃ ∈ cycleVerts C := by
    rw [← hC_123, mem_cycleVerts_ofWalk_iff, Walk.mem_support_append_iff,
      Walk.mem_support_append_iff]
    exact Or.inr (Or.inr hc₃_supp)
  have hdist_le : ∀ {a b : V}, a ∈ cycleVerts C → b ∈ cycleVerts C →
      a ∈ G.metricBall x k → b ∈ G.metricBall x k →
      loadedCycleDist C F a b ≤ 2 * k := by
    intro a b ha hb ha_ball hb_ball
    have hgeo : (loadedCycleDist C F a b : ℕ∞) ≤ G.edist a b :=
      (isGeodesicLoadedCycle_iff.mp hCF).2 a ha b hb
    have htri : G.edist a b ≤ G.edist a x + G.edist x b := G.edist_triangle
    have hax : G.edist a x ≤ k := by
      rw [edist_comm]
      exact mem_metricBall_iff.mp ha_ball
    have hxb : G.edist x b ≤ k := mem_metricBall_iff.mp hb_ball
    have hed : G.edist a b ≤ ((2 * k : ℕ) : ℕ∞) := by
      calc G.edist a b ≤ G.edist a x + G.edist x b := htri
        _ ≤ (k : ℕ∞) + (k : ℕ∞) := add_le_add hax hxb
        _ = ((2 * k : ℕ) : ℕ∞) := by push_cast; ring
    exact Nat.cast_le.mp (hgeo.trans hed)
  let P₁₂ : G.Walk c₁ c₂ := (A₁.dropUntil c₁ hc₁_supp).append (A₂.takeUntil c₂ hc₂_supp)
  let P₂₃ : G.Walk c₂ c₃ := (A₂.dropUntil c₂ hc₂_supp).append (A₃.takeUntil c₃ hc₃_supp)
  let P₃₁ : G.Walk c₃ c₁ := (A₃.dropUntil c₃ hc₃_supp).append (A₁.takeUntil c₁ hc₁_supp)
  have hP12_le : ({e : Sym2 V | e ∈ P₁₂.edges} ∩ (F : Set (Sym2 V))).ncard ≤ 2 * k :=
    ncard_inter_append_le_two_mul hW_123 hC_123 h3_not_nil hA3_load hc₁_supp hc₂_supp
      (hdist_le hc₁_verts hc₂_verts hc₁_ball hc₂_ball)
  have hP23_le : ({e : Sym2 V | e ∈ P₂₃.edges} ∩ (F : Set (Sym2 V))).ncard ≤ 2 * k :=
    ncard_inter_append_le_two_mul hW_231 hC_231 h1_not_nil hA1_load hc₂_supp hc₃_supp
      (hdist_le hc₂_verts hc₃_verts hc₂_ball hc₃_ball)
  have hP31_le : ({e : Sym2 V | e ∈ P₃₁.edges} ∩ (F : Set (Sym2 V))).ncard ≤ 2 * k :=
    ncard_inter_append_le_two_mul hW_312 hC_312 h2_not_nil hA2_load hc₃_supp hc₁_supp
      (hdist_le hc₃_verts hc₁_verts hc₃_ball hc₁_ball)
  have hF_cover : (F : Set (Sym2 V)) ⊆
      ({e : Sym2 V | e ∈ P₁₂.edges} ∩ (F : Set (Sym2 V))) ∪
      (({e : Sym2 V | e ∈ P₂₃.edges} ∩ (F : Set (Sym2 V))) ∪
        ({e : Sym2 V | e ∈ P₃₁.edges} ∩ (F : Set (Sym2 V)))) := by
    intro e heF
    have heW : e ∈ (A₁.append (A₂.append A₃)).edges := by
      rw [← SimpleCycle.mem_edges_ofWalk_iff _ hW_123, hC_123]
      exact hCF.subset_edges (Finset.mem_coe.mp heF)
    rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append] at heW
    rcases heW with heA1 | heA2 | heA3
    · rw [← A₁.take_spec hc₁_supp, Walk.edges_append, List.mem_append] at heA1
      rcases heA1 with heL | heR
      · exact Or.inr (Or.inr ⟨by simp [P₃₁, Walk.edges_append, heL], heF⟩)
      · exact Or.inl ⟨by simp [P₁₂, Walk.edges_append, heR], heF⟩
    · rw [← A₂.take_spec hc₂_supp, Walk.edges_append, List.mem_append] at heA2
      rcases heA2 with heL | heR
      · exact Or.inl ⟨by simp [P₁₂, Walk.edges_append, heL], heF⟩
      · exact Or.inr (Or.inl ⟨by simp [P₂₃, Walk.edges_append, heR], heF⟩)
    · rw [← A₃.take_spec hc₃_supp, Walk.edges_append, List.mem_append] at heA3
      rcases heA3 with heL | heR
      · exact Or.inr (Or.inl ⟨by simp [P₂₃, Walk.edges_append, heL], heF⟩)
      · exact Or.inr (Or.inr ⟨by simp [P₃₁, Walk.edges_append, heR], heF⟩)
  have hfin23 : (({e : Sym2 V | e ∈ P₂₃.edges} ∩ (F : Set (Sym2 V))) ∪
      ({e : Sym2 V | e ∈ P₃₁.edges} ∩ (F : Set (Sym2 V)))).Finite :=
    (F.finite_toSet.subset Set.inter_subset_right).union
      (F.finite_toSet.subset Set.inter_subset_right)
  have hfin123 : (({e : Sym2 V | e ∈ P₁₂.edges} ∩ (F : Set (Sym2 V))) ∪
      (({e : Sym2 V | e ∈ P₂₃.edges} ∩ (F : Set (Sym2 V))) ∪
        ({e : Sym2 V | e ∈ P₃₁.edges} ∩ (F : Set (Sym2 V))))).Finite :=
    (F.finite_toSet.subset Set.inter_subset_right).union hfin23
  have hcard_le1 : F.card ≤
      (({e : Sym2 V | e ∈ P₁₂.edges} ∩ (F : Set (Sym2 V))) ∪
        (({e : Sym2 V | e ∈ P₂₃.edges} ∩ (F : Set (Sym2 V))) ∪
          ({e : Sym2 V | e ∈ P₃₁.edges} ∩ (F : Set (Sym2 V))))).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hF_cover hfin123
  have hcard_le2 :
      (({e : Sym2 V | e ∈ P₁₂.edges} ∩ (F : Set (Sym2 V))) ∪
        (({e : Sym2 V | e ∈ P₂₃.edges} ∩ (F : Set (Sym2 V))) ∪
          ({e : Sym2 V | e ∈ P₃₁.edges} ∩ (F : Set (Sym2 V))))).ncard ≤
      ({e : Sym2 V | e ∈ P₁₂.edges} ∩ (F : Set (Sym2 V))).ncard +
        (({e : Sym2 V | e ∈ P₂₃.edges} ∩ (F : Set (Sym2 V))).ncard +
          ({e : Sym2 V | e ∈ P₃₁.edges} ∩ (F : Set (Sym2 V))).ncard) :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
  omega

/-- General geodesic loaded cycle upper bound in terms of McCarty-width (`main.tex:737–751`):
`glc G ≤ 6 * mcw G + 2` in `ℕ∞`. -/
theorem glc_le_six_mul_mcw_add_two {V : Type*} (G : SimpleGraph V) :
    glc G ≤ 6 * mcw G + 2 := by
  cases hmcw : mcw G with
  | top =>
    rw [show (6 : ℕ∞) * ⊤ + 2 = ⊤ by decide]
    exact le_top
  | coe k =>
    have hle : HasMcCartyWidthLe G k := (mcw_le_natCast_iff G k).mp hmcw.le
    calc glc G ≤ ((6 * k + 2 : ℕ) : ℕ∞) := glc_le_six_mul_mcw_add_two_of_hasMcCartyWidthLe hle
      _ = 6 * (k : ℕ∞) + 2 := by norm_cast

/-- Additive lower bound on McCarty-width (`main.tex:751–753`):
`G.odw ≤ 6 * mcw G + 3` for every simple graph `G`. -/
theorem odw_le_six_mul_mcw_add_three {V : Type u} (G : SimpleGraph V) :
    G.odw ≤ 6 * mcw G + 3 := by
  calc G.odw ≤ glc G + 1 := odw_le_glc_add_one G
    _ ≤ (6 * mcw G + 2) + 1 := add_le_add_left (glc_le_six_mul_mcw_add_two G) 1
    _ = 6 * mcw G + 3 := by rw [add_assoc, show (2 : ℕ∞) + 1 = 3 by decide]

/-- Subtracted lower bound on McCarty-width:
`G.odw - 3 ≤ 6 * mcw G` in `ℕ∞`. -/
theorem odw_sub_three_le_six_mul_mcw {V : Type u} (G : SimpleGraph V) :
    G.odw - 3 ≤ 6 * mcw G :=
  tsub_le_iff_right.mpr (odw_le_six_mul_mcw_add_three G)

end GlcAndOdwBounds

/-! ### 3. Full `\label{mccarty}` and `\label{mccarty0}` Equivalence -/

section McCartyMainTheorem

/-- Full `\label{mccarty}` and `\label{mccarty0}` equivalence in subtracted form:
`G.odw - 3 ≤ 6 * mcw G ∧ mcw G ≤ G.odw` for every simple graph `G`. -/
theorem odw_sub_three_le_six_mul_mcw_and_mcw_le_odw {V : Type u} (G : SimpleGraph V) :
    G.odw - 3 ≤ 6 * mcw G ∧ mcw G ≤ G.odw :=
  ⟨odw_sub_three_le_six_mul_mcw G, mcw_le_odw G⟩

/-- Full `\label{mccarty}` and `\label{mccarty0}` equivalence in additive form:
`G.odw ≤ 6 * mcw G + 3 ∧ mcw G ≤ G.odw` for every simple graph `G`. -/
theorem odw_le_six_mul_mcw_add_three_and_mcw_le_odw {V : Type u} (G : SimpleGraph V) :
    G.odw ≤ 6 * mcw G + 3 ∧ mcw G ≤ G.odw :=
  ⟨odw_le_six_mul_mcw_add_three G, mcw_le_odw G⟩

/-- Qualitative finiteness equivalence (`main.tex:254–256, 724–726`): `G.odw` is finite if and
only if `mcw G` is finite. -/
theorem odw_ne_top_iff_mcw_ne_top {V : Type u} (G : SimpleGraph V) :
    G.odw ≠ ⊤ ↔ mcw G ≠ ⊤ := by
  refine ⟨fun h ↦ ne_top_of_le_ne_top h (mcw_le_odw G), fun h ↦ ?_⟩
  have htop : 6 * mcw G + 3 ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨WithTop.mul_ne_top WithTop.coe_ne_top h, WithTop.coe_ne_top⟩
  exact ne_top_of_le_ne_top htop (odw_le_six_mul_mcw_add_three G)

end McCartyMainTheorem

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section McCartyWitnesses

private lemma one_le_mcw_of_not_hasMcCartyWidthLe_zero {V : Type*} {G : SimpleGraph V}
    (h : ¬ HasMcCartyWidthLe G 0) : 1 ≤ mcw G := by
  by_contra! hlt
  cases hmcw : mcw G with
  | top =>
    rw [hmcw] at hlt
    exact absurd hlt (by simp)
  | coe k =>
    rw [hmcw, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hlt
    have hk0 : k = 0 := by omega
    subst hk0
    exact h ((mcw_le_natCast_iff G 0).mp hmcw.le)

/-- Concrete `[Nontrivial]` witness on `pathGraph 3`: McCarty-width strictly separates from
outer diameter-width (`mcw (pathGraph 3) = 0 < 1 = (pathGraph 3).odw`). -/
theorem pathGraph_three_mcw_eq_zero :
    mcw (pathGraph 3) = 0 ∧ (pathGraph 3).odw = 1 ∧ mcw (pathGraph 3) < (pathGraph 3).odw := by
  have hmcw : mcw (pathGraph 3) = 0 := by
    refine le_antisymm ?_ bot_le
    exact (mcw_le_natCast_iff (pathGraph 3) 0).mpr hasMcCartyWidthLe_witnesses.1
  have hodw : (pathGraph 3).odw = 1 :=
    (isTree_pathGraph.mpr (by omega)).odw_eq_one
  refine ⟨hmcw, hodw, ?_⟩
  rw [hmcw, hodw]
  decide

/-- Concrete `[Nontrivial]` tight witness on `⊤ : SimpleGraph (Fin 3)`:
`mcw (⊤ : SimpleGraph (Fin 3)) = 1 = (⊤ : SimpleGraph (Fin 3)).odw`, while
`¬ HasMcCartyWidthLe (⊤ : SimpleGraph (Fin 3)) 0`. -/
theorem top_fin_three_mcw_eq_one :
    mcw (⊤ : SimpleGraph (Fin 3)) = 1 ∧ (⊤ : SimpleGraph (Fin 3)).odw = 1 ∧
      ¬ HasMcCartyWidthLe (⊤ : SimpleGraph (Fin 3)) 0 := by
  have hnot0 : ¬ HasMcCartyWidthLe (⊤ : SimpleGraph (Fin 3)) 0 := hasMcCartyWidthLe_witnesses.2
  have hodw : (⊤ : SimpleGraph (Fin 3)).odw = 1 := odw_top
  have hmcw_le : mcw (⊤ : SimpleGraph (Fin 3)) ≤ 1 :=
    (mcw_le_odw (⊤ : SimpleGraph (Fin 3))).trans hodw.le
  have hmcw_ge : 1 ≤ mcw (⊤ : SimpleGraph (Fin 3)) :=
    one_le_mcw_of_not_hasMcCartyWidthLe_zero hnot0
  exact ⟨le_antisymm hmcw_le hmcw_ge, hodw, hnot0⟩

/-- Concrete `[Nontrivial]` witness on `cycleGraph 4`: `1 ≤ mcw (cycleGraph 4) ∧
mcw (cycleGraph 4) ≤ 2`. -/
theorem cycleGraph_four_mcw_witness :
    1 ≤ mcw (cycleGraph 4) ∧ mcw (cycleGraph 4) ≤ 2 := by
  have hnot0 : ¬ HasMcCartyWidthLe (cycleGraph 4) 0 := by
    intro h
    obtain ⟨x, h01, h02, h12⟩ :=
      (hasMcCartyWidthLe_iff.mp h) 0 1 2 (by decide) (by decide) (by decide)
    rw [separatesInCompl_iff, metricBall_zero] at h01 h02 h12
    have hadj01 : (cycleGraph 4).Adj 0 1 := by decide
    have hadj12 : (cycleGraph 4).Adj 1 2 := by decide
    have hadj03 : (cycleGraph 4).Adj 0 3 := by decide
    have hadj32 : (cycleGraph 4).Adj 3 2 := by decide
    fin_cases x
    · obtain ⟨z, hz, hzx⟩ := h12 (Walk.cons hadj12 .nil)
      simp only [Set.mem_singleton_iff] at hzx
      subst hzx
      simp at hz
    · obtain ⟨z, hz, hzx⟩ := h02 (Walk.cons hadj03 (Walk.cons hadj32 .nil))
      simp only [Set.mem_singleton_iff] at hzx
      subst hzx
      simp at hz
    · obtain ⟨z, hz, hzx⟩ := h01 (Walk.cons hadj01 .nil)
      simp only [Set.mem_singleton_iff] at hzx
      subst hzx
      simp at hz
    · obtain ⟨z, hz, hzx⟩ := h01 (Walk.cons hadj01 .nil)
      simp only [Set.mem_singleton_iff] at hzx
      subst hzx
      simp at hz
  exact ⟨one_le_mcw_of_not_hasMcCartyWidthLe_zero hnot0,
    (mcw_le_odw (cycleGraph 4)).trans odw_cycleGraph_four.le⟩

end McCartyWitnesses

end Papers.arxiv_2306_13282
