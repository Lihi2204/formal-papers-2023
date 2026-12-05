module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.UpperBound
public import Papers.arxiv_2309_07964.MatchingAlg
public import Papers.arxiv_2309_07964.ShortestPathAlg

/-!
# Unweighted Algorithmic Path Decomposition (`arXiv:2309.07964v1`, Section 6)

Polynomial-time unweighted path decomposition algorithm implementing the `8k + 1` multiplicative
restoration tradeoff:
1. Exact computable left and right base-fault decision procedures (`checkLeftBaseFault`,
   `checkRightBaseFault`) implementing the `d(x_i, x_{i+1} \mid e_b \leadsto e)` distance
   formulas in `WithTop ℕ` (`baseFault_formula_iff_left`, `baseFault_formula_iff_right`).
2. `faultReduce` and correctness theorem `faultReduce_spec`, with explicit polynomial step bound
`faultReduceSteps_le`.
3. `computeSubpaths` via discrete binary search over subpath
   endpoints, proving `computeSubpaths_spec` with at most `8k + 1`
   `(f / k)`-fault replacement subpaths and explicit polynomial runtime `computeSubpathsSteps_le`.

## Main declarations

- `Papers.arxiv_2309_07964.checkLeftBaseFault` and
  `Papers.arxiv_2309_07964.checkRightBaseFault`: computable base-fault decision predicates.
- `Papers.arxiv_2309_07964.faultReduce` and `Papers.arxiv_2309_07964.faultReduce_spec`:
  computable fault-set reduction returning `F_i ⊆ F` with saturating left and right FS-pair
  injections.
- `Papers.arxiv_2309_07964.computeSubpaths` and
  `Papers.arxiv_2309_07964.computeSubpaths_spec`: polynomial-time unweighted restoration
  algorithm producing a `WalkPartition` of length at most `8k + 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v1`, Section 6):
- Section 6.1 Base-fault distance lemma (lines 795–825): `checkLeftBaseFault_iff_isLeftBaseFault`,
  `checkRightBaseFault_iff_isRightBaseFault`.
- Section 6.1 `\label{alg:faultreduce}` & `\label{lem:faultreducecorrect}`: `faultReduce`,
  `faultReduce_spec`, `faultReduceSteps_le`.
- Section 6.2 `\label{alg:computesubpaths}` & Section 1 `\label{thm:intromainalg}`:
  `computeSubpaths`, `computeSubpaths_spec`, `computeSubpathsSteps_le`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section BaseFaultFormula

/-- Boolean adjacency predicate of simple graph `G` for computable distance queries. -/
def adjGraphBool {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Bool :=
  decide (G.Adj u v)

lemma adjGraphBool_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjGraphBool G u v = true ↔ G.Adj u v :=
  decide_eq_true_iff

/-- Boolean adjacency predicate of `G.deleteEdges F` for computable distance queries. -/
def adjDelBool {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (u v : V) : Bool :=
  decide (G.Adj u v ∧ s(u, v) ∉ F)

lemma adjDelBool_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (u v : V) :
    adjDelBool G F u v = true ↔ (G.deleteEdges (F : Set (Sym2 V))).Adj u v := by
  simp [adjDelBool, SimpleGraph.deleteEdges_adj]

private lemma splitWalkAtEdge {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) {e : Sym2 V}, e ∈ w.edges →
      ∃ (a b : V) (pref : G.Walk u a) (hadj : G.Adj a b) (suff : G.Walk b v),
        s(a, b) = e ∧ w = pref.append (Walk.cons hadj suff)
  | _, _, .nil, _, he => by simp at he
  | u, _, .cons (v := z) hadj w', e, he => by
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨u, z, Walk.nil, hadj, w', rfl, rfl⟩
    · obtain ⟨a, b, pref, hadj', suff, hab, hweq⟩ := splitWalkAtEdge w' he'
      refine ⟨a, b, Walk.cons hadj pref, hadj', suff, hab, ?_⟩
      rw [Walk.cons_append, hweq]

private lemma firstFault_unique_of_append {V : Type*} {G : SimpleGraph V}
    (F : Finset (Sym2 V)) :
    ∀ {u a₁ b₁ a₂ b₂ v : V}
      (p₁ : G.Walk u a₁) (h₁ : G.Adj a₁ b₁) (s₁ : G.Walk b₁ v)
      (p₂ : G.Walk u a₂) (h₂ : G.Adj a₂ b₂) (s₂ : G.Walk b₂ v),
      (∀ e ∈ p₁.edges, e ∉ F) → s(a₁, b₁) ∈ F →
      (∀ e ∈ p₂.edges, e ∉ F) → s(a₂, b₂) ∈ F →
      p₁.append (Walk.cons h₁ s₁) = p₂.append (Walk.cons h₂ s₂) →
      s(a₁, b₁) = s(a₂, b₂)
  | _, _, _, _, _, _, .nil, _, _, .nil, _, _, _, _, _, _, heq => by
    simp only [Walk.nil_append, Walk.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    rfl
  | _, _, _, _, _, _, .nil, _, _, .cons _ p₂', _, _, _, hs₁, hp₂, _, heq => by
    simp only [Walk.nil_append, Walk.cons_append, Walk.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    exact absurd hs₁ (hp₂ s(_, _) (by simp))
  | _, _, _, _, _, _, .cons _ p₁', _, _, .nil, _, _, hp₁, _, _, hs₂, heq => by
    simp only [Walk.nil_append, Walk.cons_append, Walk.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    exact absurd hs₂ (hp₁ s(_, _) (by simp))
  | _, _, _, _, _, _, .cons _ p₁', h₁, s₁, .cons _ p₂', h₂, s₂, hp₁, hs₁, hp₂, hs₂, heq => by
    simp only [Walk.cons_append, Walk.cons.injEq] at heq
    rcases heq with ⟨rfl, heq_tl⟩
    exact firstFault_unique_of_append F p₁' h₁ s₁ p₂' h₂ s₂
      (fun e he ↦ hp₁ e (by simp [he])) hs₁
      (fun e he ↦ hp₂ e (by simp [he])) hs₂ (eq_of_heq heq_tl)

private lemma firstFaultWalk_append_cons_of_avoid {V : Type*} {G : SimpleGraph V}
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {u a b v : V}
    (pref : G.Walk u a) (hadj : G.Adj a b) (suff : G.Walk b v)
    (hp : ∀ e' ∈ pref.edges, e' ∉ F) (hsab : s(a, b) ∈ F)
    (hne : ∃ e' ∈ (pref.append (Walk.cons hadj suff)).edges, e' ∈ F) :
    (firstFaultWalk F (pref.append (Walk.cons hadj suff)) hne).1 = s(a, b) := by
  rcases hres : firstFaultWalk F (pref.append (Walk.cons hadj suff)) hne with
    ⟨e0, a0, b0, pref0, hadj0, suff0, hab0, he0F, hp0, hweq⟩
  dsimp only
  rw [← hab0]
  exact (firstFault_unique_of_append F pref hadj suff pref0 hadj0 suff0
    hp hsab hp0 (hab0 ▸ he0F) hweq).symm

/-- Endpoint-ordered base-fault score in `WithTop ℕ` when `e_b = e`. -/
def sameEdgePairScore {V : Type*} (dG dGF : V → V → WithTop ℕ) (s t : V) :
    V → V → WithTop ℕ :=
  fun a b ↦ min (dGF s a + 1 + dG b t) (dGF s b + 1 + dG a t)

lemma sameEdgePairScore_symm {V : Type*} (dG dGF : V → V → WithTop ℕ) (s t a b : V) :
    sameEdgePairScore dG dGF s t a b = sameEdgePairScore dG dGF s t b a :=
  min_comm _ _

/-- Endpoint-ordered base-fault score in `WithTop ℕ` when `e_b ≠ e`. -/
def diffEdgeQuadScore {V : Type*} (dG dGF : V → V → WithTop ℕ) (s t : V)
    (a b x y : V) : WithTop ℕ :=
  min
    (min (dGF s a + dG b x + dG y t + 2) (dGF s a + dG b y + dG x t + 2))
    (min (dGF s b + dG a x + dG y t + 2) (dGF s b + dG a y + dG x t + 2))

lemma diffEdgeQuadScore_symm_fst {V : Type*} (dG dGF : V → V → WithTop ℕ) (s t : V)
    (a b x y : V) :
    diffEdgeQuadScore dG dGF s t a b x y = diffEdgeQuadScore dG dGF s t b a x y :=
  min_comm _ _

lemma diffEdgeQuadScore_symm_snd {V : Type*} (dG dGF : V → V → WithTop ℕ) (s t : V)
    (a b x y : V) :
    diffEdgeQuadScore dG dGF s t a b x y = diffEdgeQuadScore dG dGF s t a b y x := by
  simp only [diffEdgeQuadScore]
  rw [min_comm (dGF s a + dG b x + dG y t + 2), min_comm (dGF s b + dG a x + dG y t + 2)]

/-- Symmetric Section 6 formula `d(s, t \mid e_b \leadsto e)` in `WithTop ℕ` evaluated using
distance functions `dG` (in `G`) and `dGF` (in `G \ F`). -/
def leftBaseScore {V : Type*} [DecidableEq V] (dG dGF : V → V → WithTop ℕ)
    (s t : V) (e_b e : Sym2 V) : WithTop ℕ :=
  if e_b = e then
    e_b.lift ⟨sameEdgePairScore dG dGF s t, sameEdgePairScore_symm dG dGF s t⟩
  else
    Sym2.lift₂ ⟨diffEdgeQuadScore dG dGF s t, fun a b x y ↦
      ⟨diffEdgeQuadScore_symm_fst dG dGF s t a b x y,
       diffEdgeQuadScore_symm_snd dG dGF s t a b x y⟩⟩ e_b e

private lemma leftBaseScore_mk_eq {V : Type*} [DecidableEq V] (dG dGF : V → V → WithTop ℕ)
    (s t a b : V) :
    leftBaseScore dG dGF s t s(a, b) s(a, b) = sameEdgePairScore dG dGF s t a b := by
  simp [leftBaseScore]

private lemma leftBaseScore_mk_ne {V : Type*} [DecidableEq V] (dG dGF : V → V → WithTop ℕ)
    (s t a b x y : V) (hne : s(a, b) ≠ s(x, y)) :
    leftBaseScore dG dGF s t s(a, b) s(x, y) = diffEdgeQuadScore dG dGF s t a b x y := by
  simp [leftBaseScore, hne]

/-- Exactness of the Section 6 unweighted base-fault formula `leftBaseScore`: for `e_b, e ∈ F`,
`leftBaseScore ... < (π'.length : WithTop ℕ) ↔ IsLeftBaseFault G F π' e_b e`. -/
theorem leftBaseScore_lt_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π' : G.Walk s t) {e_b e : Sym2 V} (hebF : e_b ∈ F) (heF : e ∈ F) :
    leftBaseScore (fun u v ↦ bfsDist verts (adjGraphBool G) u v)
      (fun u v ↦ bfsDist verts (adjDelBool G F) u v) s t e_b e < (π'.length : WithTop ℕ) ↔
      IsLeftBaseFault G F π' e_b e := by
  let dG := fun u v ↦ bfsDist verts (adjGraphBool G) u v
  let dGF := fun u v ↦ bfsDist verts (adjDelBool G F) u v
  have hdG : ∀ u v, dG u v = G.edist u v := fun u v ↦
    bfsDist_eq_edist verts hverts (adjGraphBool G) (adjGraphBool_iff G) u v
  have hdGF : ∀ u v, dGF u v = (G.deleteEdges (F : Set (Sym2 V))).edist u v := fun u v ↦
    bfsDist_eq_edist verts hverts (adjDelBool G F) (adjDelBool_iff G F) u v
  have he_adj : ∀ a b : V, s(a, b) ∈ F → G.Adj a b := fun a b hmem ↦ by
    have hes := hF_edge s(a, b) hmem
    simpa [SimpleGraph.mem_edgeSet] using hes
  constructor
  · intro hlt
    have build_same : ∀ a b : V, s(a, b) = e_b → e_b = e →
        dGF s a + 1 + dG b t < (π'.length : WithTop ℕ) → IsLeftBaseFault G F π' e_b e := by
      intro a b hab heq hterm
      have hadj_ab : G.Adj a b := he_adj a b (hab ▸ hebF)
      obtain ⟨m1, hm1⟩ : ∃ m1 : ℕ, dGF s a = m1 := by
        cases h1 : dGF s a with
        | top => rw [h1] at hterm; simp at hterm
        | coe n => exact ⟨n, rfl⟩
      obtain ⟨m3, hm3⟩ : ∃ m3 : ℕ, dG b t = m3 := by
        cases h3 : dG b t with
        | top => rw [h3] at hterm; simp at hterm
        | coe n => exact ⟨n, rfl⟩
      obtain ⟨p1, hp1⟩ := exists_walk_of_bfsDist_eq_coe verts hverts (adjDelBool G F)
        (adjDelBool_iff G F) hm1
      obtain ⟨p3, hp3⟩ := exists_walk_of_bfsDist_eq_coe verts hverts (adjGraphBool G)
        (adjGraphBool_iff G) hm3
      let p1' := walkOfDeleteEdges (F : Set (Sym2 V)) p1
      let w : G.Walk s t := p1'.append (Walk.cons hadj_ab p3)
      have hlen_w : w.length < π'.length := by
        rw [hm1, hm3] at hterm
        have hlen_eq : w.length = m1 + 1 + m3 := by
          simp [w, p1', hp1, hp3]; omega
        have hlt_nat : m1 + 1 + m3 < π'.length := by
          norm_cast at hterm
        omega
      have he_mem : e ∈ w.edges := by
        rw [← heq, ← hab]
        simp [w]
      have hne : ∃ e' ∈ w.edges, e' ∈ F := ⟨e, he_mem, heF⟩
      rw [isLeftBaseFault_iff_dec]
      refine ⟨w, hlen_w, he_mem, hne, ?_⟩
      rw [← hab]
      exact firstFaultWalk_append_cons_of_avoid F p1' hadj_ab p3
        (walkOfDeleteEdges_avoids (F : Set (Sym2 V)) p1) (hab ▸ hebF) hne
    have build_diff : ∀ a b x y : V, s(a, b) = e_b → s(x, y) = e →
        dGF s a + dG b x + dG y t + 2 < (π'.length : WithTop ℕ) →
        IsLeftBaseFault G F π' e_b e := by
      intro a b x y hab hxy hterm
      have hadj_ab : G.Adj a b := he_adj a b (hab ▸ hebF)
      have hadj_xy : G.Adj x y := he_adj x y (hxy ▸ heF)
      obtain ⟨m1, hm1⟩ : ∃ m1 : ℕ, dGF s a = m1 := by
        cases h1 : dGF s a with
        | top => rw [h1] at hterm; simp at hterm
        | coe n => exact ⟨n, rfl⟩
      obtain ⟨m2, hm2⟩ : ∃ m2 : ℕ, dG b x = m2 := by
        cases h2 : dG b x with
        | top => rw [h2] at hterm; simp at hterm
        | coe n => exact ⟨n, rfl⟩
      obtain ⟨m3, hm3⟩ : ∃ m3 : ℕ, dG y t = m3 := by
        cases h3 : dG y t with
        | top => rw [h3] at hterm; simp at hterm
        | coe n => exact ⟨n, rfl⟩
      obtain ⟨p1, hp1⟩ := exists_walk_of_bfsDist_eq_coe verts hverts (adjDelBool G F)
        (adjDelBool_iff G F) hm1
      obtain ⟨p2, hp2⟩ := exists_walk_of_bfsDist_eq_coe verts hverts (adjGraphBool G)
        (adjGraphBool_iff G) hm2
      obtain ⟨p3, hp3⟩ := exists_walk_of_bfsDist_eq_coe verts hverts (adjGraphBool G)
        (adjGraphBool_iff G) hm3
      let p1' := walkOfDeleteEdges (F : Set (Sym2 V)) p1
      let w : G.Walk s t := p1'.append (Walk.cons hadj_ab (p2.append (Walk.cons hadj_xy p3)))
      have hlen_w : w.length < π'.length := by
        rw [hm1, hm2, hm3] at hterm
        have hlen_eq : w.length = m1 + m2 + m3 + 2 := by
          simp [w, p1', hp1, hp2, hp3]; omega
        have hlt_nat : m1 + m2 + m3 + 2 < π'.length := by
          norm_cast at hterm
        omega
      have he_mem : e ∈ w.edges := by
        rw [← hxy]
        simp [w]
      have hne : ∃ e' ∈ w.edges, e' ∈ F := ⟨e, he_mem, heF⟩
      rw [isLeftBaseFault_iff_dec]
      refine ⟨w, hlen_w, he_mem, hne, ?_⟩
      rw [← hab]
      exact firstFaultWalk_append_cons_of_avoid F p1' hadj_ab _
        (walkOfDeleteEdges_avoids (F : Set (Sym2 V)) p1) (hab ▸ hebF) hne
    by_cases heq : e_b = e
    · induction e_b using Sym2.ind with
      | _ a b =>
        subst heq
        rw [leftBaseScore_mk_eq, sameEdgePairScore, min_lt_iff] at hlt
        rcases hlt with h1 | h2
        · exact build_same a b rfl rfl h1
        · exact build_same b a (Sym2.eq_swap) rfl h2
    · induction e_b using Sym2.ind with
      | _ a b =>
        induction e using Sym2.ind with
        | _ x y =>
          rw [leftBaseScore_mk_ne _ _ _ _ _ _ _ _ heq, diffEdgeQuadScore] at hlt
          simp only [min_lt_iff] at hlt
          rcases hlt with (h1 | h2) | (h3 | h4)
          · exact build_diff a b x y rfl rfl h1
          · exact build_diff a b y x rfl Sym2.eq_swap h2
          · exact build_diff b a x y Sym2.eq_swap rfl h3
          · exact build_diff b a y x Sym2.eq_swap Sym2.eq_swap h4
  · intro hbase
    obtain ⟨w, hshort, he_w, hne, hfst⟩ := (isLeftBaseFault_iff_dec G F π' e_b e).mp hbase
    rcases hres : firstFaultWalk F w hne with
      ⟨e0, a, b, pref, hadj_ab, suff, hab, he0F, havoid, hweq⟩
    rw [hres] at hfst
    dsimp only at hfst
    subst hfst
    have hpref_ed : dGF s a ≤ pref.length := by
      rw [hdGF, ← length_walkToDeleteEdges (F : Set (Sym2 V)) pref
        fun e' he' hmem ↦ havoid e' he' hmem]
      exact (G.deleteEdges (F : Set (Sym2 V))).edist_le _
    have hlen_w : pref.length + 1 + suff.length = w.length := by
      have := congrArg Walk.length hweq
      rw [Walk.length_append, Walk.length_cons] at this
      omega
    by_cases heq : e0 = e
    · subst heq
      rw [← hab, leftBaseScore_mk_eq, sameEdgePairScore]
      have hsuff_ed : dG b t ≤ suff.length := by
        rw [hdG]; exact G.edist_le suff
      refine lt_of_le_of_lt (min_le_left _ _) ?_
      have hsum : dGF s a + 1 + dG b t ≤ (w.length : WithTop ℕ) := by
        calc dGF s a + 1 + dG b t
            ≤ (pref.length : WithTop ℕ) + 1 + (suff.length : WithTop ℕ) :=
              add_le_add (add_le_add hpref_ed le_rfl) hsuff_ed
          _ = (w.length : WithTop ℕ) := by
              norm_cast
      exact lt_of_le_of_lt hsum (Nat.cast_lt.mpr hshort)
    · have he_suff : e ∈ suff.edges := by
        rw [hweq, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he_w
        rcases he_w with hp | rfl | hs
        · exact absurd heF (havoid e hp)
        · exact absurd hab.symm heq
        · exact hs
      obtain ⟨x, y, mid, _, tail, hxy, hsuff_eq⟩ := splitWalkAtEdge suff he_suff
      have hlen_suff : mid.length + 1 + tail.length = suff.length := by
        have := congrArg Walk.length hsuff_eq
        rw [Walk.length_append, Walk.length_cons] at this
        omega
      have hmid_ed : dG b x ≤ mid.length := by rw [hdG]; exact G.edist_le mid
      have htail_ed : dG y t ≤ tail.length := by rw [hdG]; exact G.edist_le tail
      have hsum : dGF s a + dG b x + dG y t + 2 ≤ (w.length : WithTop ℕ) := by
        calc dGF s a + dG b x + dG y t + 2
            ≤ (pref.length : WithTop ℕ) + (mid.length : WithTop ℕ) +
                (tail.length : WithTop ℕ) + 2 :=
              add_le_add (add_le_add (add_le_add hpref_ed hmid_ed) htail_ed) le_rfl
          _ = (w.length : WithTop ℕ) := by
              norm_cast; omega
      have hbound : dGF s a + dG b x + dG y t + 2 < (π'.length : WithTop ℕ) :=
        lt_of_le_of_lt hsum (Nat.cast_lt.mpr hshort)
      rw [← hab, ← hxy, leftBaseScore_mk_ne _ _ _ _ _ _ _ _ (by rw [hab, hxy]; exact heq),
        diffEdgeQuadScore]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hbound

/-- Computable Boolean check for whether `e_b ∈ F` is a left base fault of `e ∈ F` along
`π'`. -/
def checkLeftBaseFault {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) : Bool :=
  decide (leftBaseScore (fun a b ↦ bfsDist verts (adjGraphBool G) a b)
    (fun a b ↦ bfsDist verts (adjDelBool G F) a b) u v e_b e < (π'.length : WithTop ℕ))

/-- Computable Boolean check for whether `e_b ∈ F` is a right base fault of `e ∈ F` along
`π'` (symmetric left base fault on `π'.reverse`). -/
def checkRightBaseFault {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) : Bool :=
  checkLeftBaseFault G verts F π'.reverse e_b e

lemma checkLeftBaseFault_iff_isLeftBaseFault {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) {e_b e : Sym2 V} (hebF : e_b ∈ F) (heF : e ∈ F) :
    checkLeftBaseFault G verts F π' e_b e = true ↔ IsLeftBaseFault G F π' e_b e := by
  rw [checkLeftBaseFault, decide_eq_true_eq]
  exact leftBaseScore_lt_iff verts hverts F hF_edge π' hebF heF

lemma checkRightBaseFault_iff_isRightBaseFault {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) {e_b e : Sym2 V} (hebF : e_b ∈ F) (heF : e ∈ F) :
    checkRightBaseFault G verts F π' e_b e = true ↔ IsRightBaseFault G F π' e_b e := by
  dsimp only [checkRightBaseFault]
  rw [isRightBaseFault_def]
  exact checkLeftBaseFault_iff_isLeftBaseFault verts hverts F hF_edge π'.reverse hebF heF

/-- Explicit step count for one call to `checkLeftBaseFault` (or `checkRightBaseFault`): at most
`12` shortest-path computations over `verts`. -/
def checkBaseFaultSteps {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u : V} (e_b e : Sym2 V) : ℕ :=
  if e_b = e then
    e_b.lift ⟨fun a b ↦
      bfsSteps verts (adjDelBool G F) u + bfsSteps verts (adjGraphBool G) a +
      bfsSteps verts (adjDelBool G F) u + bfsSteps verts (adjGraphBool G) b + 1,
      fun a b ↦ by dsimp only; omega⟩
  else
    Sym2.lift₂ ⟨fun a b x y ↦
      bfsSteps verts (adjDelBool G F) u + bfsSteps verts (adjGraphBool G) b +
      bfsSteps verts (adjGraphBool G) y + bfsSteps verts (adjDelBool G F) u +
      bfsSteps verts (adjGraphBool G) b + bfsSteps verts (adjGraphBool G) x +
      bfsSteps verts (adjDelBool G F) u + bfsSteps verts (adjGraphBool G) a +
      bfsSteps verts (adjGraphBool G) y + bfsSteps verts (adjDelBool G F) u +
      bfsSteps verts (adjGraphBool G) a + bfsSteps verts (adjGraphBool G) x + 1,
      fun _ _ _ _ ↦ by dsimp only; exact ⟨by omega, by omega⟩⟩ e_b e

lemma checkBaseFaultSteps_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (u : V) (e_b e : Sym2 V) :
    checkBaseFaultSteps G verts F (u := u) e_b e ≤
      12 * shortestPathOpBound verts.length + 1 := by
  unfold checkBaseFaultSteps
  split_ifs
  · induction e_b using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk]
      have h1 := bfsSteps_le verts (adjDelBool G F) u
      have h2 := bfsSteps_le verts (adjGraphBool G) a
      have h3 := bfsSteps_le verts (adjGraphBool G) b
      omega
  · induction e_b using Sym2.ind with
    | _ a b =>
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.lift₂_mk]
        have h1 := bfsSteps_le verts (adjDelBool G F) u
        have h2 := bfsSteps_le verts (adjGraphBool G) a
        have h3 := bfsSteps_le verts (adjGraphBool G) b
        have h4 := bfsSteps_le verts (adjGraphBool G) x
        have h5 := bfsSteps_le verts (adjGraphBool G) y
        omega

end BaseFaultFormula

section FaultReduceAlg

/-- Iterative fault-set reduction loop: repeatedly checks left and
right base-fault matchings via `bipartiteMatchOrHall`, replacing any Hall-violating subset `A`
by its base-fault neighborhood `B ⊆ F` until both sides saturate. -/
def faultReduceAux {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) : ℕ → Finset (Sym2 V) → Finset (Sym2 V)
  | 0, F_i => F_i
  | fuel + 1, F_i =>
    let adjL : Sym2 V → Sym2 V → Bool := fun e e_b ↦ checkLeftBaseFault G verts F π' e_b e
    let adjR : Sym2 V → Sym2 V → Bool := fun e e_b ↦ checkRightBaseFault G verts F π' e_b e
    let sL := sym2Sort F_i
    let sR := sym2Sort F
    match bipartiteMatchOrHall sL sR adjL with
    | Sum.inr ⟨A, _⟩ =>
      let B := F.filter fun e_b ↦ ∃ e ∈ A, adjL e e_b = true
      let F_i' := (F_i \ A) ∪ B
      if F_i'.card < F_i.card then faultReduceAux G verts F π' fuel F_i' else F_i
    | Sum.inl _ =>
      match bipartiteMatchOrHall sL sR adjR with
      | Sum.inr ⟨A, _⟩ =>
        let B := F.filter fun e_b ↦ ∃ e ∈ A, adjR e e_b = true
        let F_i' := (F_i \ A) ∪ B
        if F_i'.card < F_i.card then faultReduceAux G verts F π' fuel F_i' else F_i
      | Sum.inl _ => F_i

/-- **FaultReduce Subroutine**: starts from `F_i := F` and reduces
until `F_i` admits saturating left and right base-fault injections into `F`. -/
def faultReduce {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) : Finset (Sym2 V) :=
  faultReduceAux G verts F π' (F.card + 1) F

private lemma sdiff_union_card_lt {α : Type*} [DecidableEq α] (F_i A B : Finset α)
    (hAFi : A ⊆ F_i)
    (hB_lt : B.card < A.card) : ((F_i \ A) ∪ B).card < F_i.card := by
  have h1 := Finset.card_union_le (F_i \ A) B
  rw [Finset.card_sdiff_of_subset hAFi] at h1
  have h2 : A.card ≤ F_i.card := Finset.card_le_card hAFi
  omega

private lemma faultReduceAux_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F) :
    ∀ (fuel : ℕ) (F_i : Finset (Sym2 V)), F_i ⊆ F → F_i.card < fuel →
      IsReplacementPathFor G (F_i : Set (Sym2 V)) π' →
      let F_out := faultReduceAux G verts F π' fuel F_i
      F_out ⊆ F ∧ IsReplacementPathFor G (F_out : Set (Sym2 V)) π' ∧
        (∃ φ_L : F_out → F, Function.Injective φ_L ∧
          ∀ e : F_out, IsLeftBaseFault G F π' (φ_L e).1 e.1) ∧
        (∃ φ_R : F_out → F, Function.Injective φ_R ∧
          ∀ e : F_out, IsRightBaseFault G F π' (φ_R e).1 e.1)
  | 0, _, _, hlt, _ => False.elim (by omega)
  | fuel + 1, F_i, hFiF, hlt, hrep => by
    dsimp only
    let adjL : Sym2 V → Sym2 V → Bool := fun e e_b ↦ checkLeftBaseFault G verts F π' e_b e
    let adjR : Sym2 V → Sym2 V → Bool := fun e e_b ↦ checkRightBaseFault G verts F π' e_b e
    let sL := sym2Sort F_i
    let sR := sym2Sort F
    have hsL : sL.toFinset = F_i := toFinset_sym2Sort F_i
    have hsR : sR.toFinset = F := toFinset_sym2Sort F
    rcases hmL : bipartiteMatchOrHall sL sR adjL with
      ⟨fL, hfL_inj, hfL_adj⟩ | ⟨A, hAsL, hhall⟩
    · rcases hmR : bipartiteMatchOrHall sL sR adjR with
        ⟨fR, hfR_inj, hfR_adj⟩ | ⟨A, hAsL, hhall⟩
      · have hF_eq : faultReduceAux G verts F π' (fuel + 1) F_i = F_i := by
          rw [faultReduceAux]
          dsimp only
          rw [hmL]
          dsimp only
          rw [hmR]
        rw [hF_eq]
        refine ⟨hFiF, hrep, ?_, ?_⟩
        · let castL : F_i → sL.toFinset := fun e ↦ ⟨e.1, hsL.symm ▸ e.2⟩
          let castR : sR.toFinset → F := fun b ↦ ⟨b.1, hsR ▸ b.2⟩
          refine ⟨fun e ↦ castR (fL (castL e)), ?_, fun e ↦ ?_⟩
          · intro e₁ e₂ heq
            have heq1 : (fL (castL e₁)).1 = (fL (castL e₂)).1 :=
              congrArg (fun x : F ↦ x.1) heq
            have heq2 : castL e₁ = castL e₂ := hfL_inj (Subtype.ext heq1)
            exact Subtype.ext (congrArg (fun x : sL.toFinset ↦ x.1) heq2)
          · have hadj := hfL_adj (castL e)
            have hebF : (castR (fL (castL e))).1 ∈ F := (castR _).2
            have heF : e.1 ∈ F := hFiF e.2
            exact (checkLeftBaseFault_iff_isLeftBaseFault verts hverts F hF_edge π' hebF heF).mp
              hadj
        · let castL : F_i → sL.toFinset := fun e ↦ ⟨e.1, hsL.symm ▸ e.2⟩
          let castR : sR.toFinset → F := fun b ↦ ⟨b.1, hsR ▸ b.2⟩
          refine ⟨fun e ↦ castR (fR (castL e)), ?_, fun e ↦ ?_⟩
          · intro e₁ e₂ heq
            have heq1 : (fR (castL e₁)).1 = (fR (castL e₂)).1 :=
              congrArg (fun x : F ↦ x.1) heq
            have heq2 : castL e₁ = castL e₂ := hfR_inj (Subtype.ext heq1)
            exact Subtype.ext (congrArg (fun x : sL.toFinset ↦ x.1) heq2)
          · have hadj := hfR_adj (castL e)
            have hebF : (castR (fR (castL e))).1 ∈ F := (castR _).2
            have heF : e.1 ∈ F := hFiF e.2
            exact (checkRightBaseFault_iff_isRightBaseFault verts hverts F hF_edge π' hebF
              heF).mp hadj
      · have hAFi : A ⊆ F_i := hsL ▸ hAsL
        let B := F.filter fun e_b ↦ ∃ e ∈ A, adjR e e_b = true
        have hBF : B ⊆ F := Finset.filter_subset _ _
        have hBeq : B = A.biUnion fun a ↦ sR.toFinset.filter (adjR a · = true) := by
          ext e_b
          simp only [B, Finset.mem_filter, Finset.mem_biUnion, hsR]
          exact ⟨fun ⟨hf, e, heA, hadj⟩ ↦ ⟨e, heA, hf, hadj⟩,
            fun ⟨e, heA, hf, hadj⟩ ↦ ⟨hf, e, heA, hadj⟩⟩
        have hcard_lt : ((F_i \ A) ∪ B).card < F_i.card := by
          rw [hBeq]
          exact sdiff_union_card_lt F_i A _ hAFi hhall
        have hF_eq : faultReduceAux G verts F π' (fuel + 1) F_i =
            faultReduceAux G verts F π' fuel ((F_i \ A) ∪ B) := by
          rw [faultReduceAux]
          dsimp only
          rw [hmL]
          dsimp only
          rw [hmR]
          dsimp only
          change (if ((F_i \ A) ∪ B).card < F_i.card then
            faultReduceAux G verts F π' fuel ((F_i \ A) ∪ B) else F_i) = _
          simp only [hcard_lt, ↓reduceIte]
        rw [hF_eq]
        have hrep' : IsReplacementPathFor G (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V))
            π' := by
          refine hall_reduce_valid_right G F F_i A B hFiF hBF π' havoid hrep ?_
          intro e heA e_b hebF hbase
          refine Finset.mem_filter.mpr ⟨hebF, e, heA, ?_⟩
          exact (checkRightBaseFault_iff_isRightBaseFault verts hverts F hF_edge π' hebF
            (hFiF (hAFi heA))).mpr hbase
        exact faultReduceAux_spec G verts hverts F hF_edge π' havoid fuel ((F_i \ A) ∪ B)
          (Finset.union_subset (Finset.sdiff_subset.trans hFiF) hBF) (by omega) hrep'
    · have hAFi : A ⊆ F_i := hsL ▸ hAsL
      let B := F.filter fun e_b ↦ ∃ e ∈ A, adjL e e_b = true
      have hBF : B ⊆ F := Finset.filter_subset _ _
      have hBeq : B = A.biUnion fun a ↦ sR.toFinset.filter (adjL a · = true) := by
        ext e_b
        simp only [B, Finset.mem_filter, Finset.mem_biUnion, hsR]
        exact ⟨fun ⟨hf, e, heA, hadj⟩ ↦ ⟨e, heA, hf, hadj⟩,
          fun ⟨e, heA, hf, hadj⟩ ↦ ⟨hf, e, heA, hadj⟩⟩
      have hcard_lt : ((F_i \ A) ∪ B).card < F_i.card := by
        rw [hBeq]
        exact sdiff_union_card_lt F_i A _ hAFi hhall
      have hF_eq : faultReduceAux G verts F π' (fuel + 1) F_i =
          faultReduceAux G verts F π' fuel ((F_i \ A) ∪ B) := by
        rw [faultReduceAux]
        dsimp only
        rw [hmL]
        dsimp only
        change (if ((F_i \ A) ∪ B).card < F_i.card then
          faultReduceAux G verts F π' fuel ((F_i \ A) ∪ B) else F_i) = _
        simp only [hcard_lt, ↓reduceIte]
      rw [hF_eq]
      have hrep' : IsReplacementPathFor G (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V))
          π' := by
        refine hall_reduce_valid_left G F F_i A B hFiF hBF π' havoid hrep ?_
        intro e heA e_b hebF hbase
        refine Finset.mem_filter.mpr ⟨hebF, e, heA, ?_⟩
        exact (checkLeftBaseFault_iff_isLeftBaseFault verts hverts F hF_edge π' hebF
          (hFiF (hAFi heA))).mpr hbase
      exact faultReduceAux_spec G verts hverts F hF_edge π' havoid fuel ((F_i \ A) ∪ B)
        (Finset.union_subset (Finset.sdiff_subset.trans hFiF) hBF) (by omega) hrep'

/-- **FaultReduce Correctness**: Given a shortest walk `π'` in
`G \ F`, `faultReduce G verts F π'` returns `F_i ⊆ F` such that `π'` is a shortest walk in
`G \ F_i` and admits saturating left and right base-fault injections `φ_L, φ_R : F_i → F`. -/
theorem faultReduce_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π') :
    let F_i := faultReduce G verts F π'
    F_i ⊆ F ∧ IsReplacementPathFor G (F_i : Set (Sym2 V)) π' ∧
      (∃ φ_L : F_i → F, Function.Injective φ_L ∧
        ∀ e : F_i, IsLeftBaseFault G F π' (φ_L e).1 e.1) ∧
      (∃ φ_R : F_i → F, Function.Injective φ_R ∧
        ∀ e : F_i, IsRightBaseFault G F π' (φ_R e).1 e.1) :=
  faultReduceAux_spec G verts hverts F hF_edge π' hrep.1 (F.card + 1) F
    Finset.Subset.rfl (Nat.lt_succ_self _) hrep

/-- Explicit operation count of `faultReduceAux G verts F π' fuel F_i`. -/
def faultReduceAuxSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) : ℕ → Finset (Sym2 V) → ℕ
  | 0, _ => 1
  | fuel + 1, F_i =>
    let adjL : Sym2 V → Sym2 V → Bool := fun e e_b ↦ checkLeftBaseFault G verts F π' e_b e
    let adjR : Sym2 V → Sym2 V → Bool := fun e e_b ↦ checkRightBaseFault G verts F π' e_b e
    let sL := sym2Sort F_i
    let sR := sym2Sort F
    let costL := bipartiteMatchSteps sL sR adjL +
      F_i.card * F.card * (12 * shortestPathOpBound verts.length + 1)
    match bipartiteMatchOrHall sL sR adjL with
    | Sum.inr ⟨A, _⟩ =>
      let B := F.filter fun e_b ↦ ∃ e ∈ A, adjL e e_b = true
      let F_i' := (F_i \ A) ∪ B
      costL + F.card * A.card + 1 +
        if F_i'.card < F_i.card then faultReduceAuxSteps G verts F π' fuel F_i' else 1
    | Sum.inl _ =>
      let costR := bipartiteMatchSteps sL sR adjR +
        F_i.card * F.card * (12 * shortestPathOpBound verts.length + 1)
      match bipartiteMatchOrHall sL sR adjR with
      | Sum.inr ⟨A, _⟩ =>
        let B := F.filter fun e_b ↦ ∃ e ∈ A, adjR e e_b = true
        let F_i' := (F_i \ A) ∪ B
        costL + costR + F.card * A.card + 1 +
          if F_i'.card < F_i.card then faultReduceAuxSteps G verts F π' fuel F_i' else 1
      | Sum.inl _ => costL + costR + 1

/-- Total explicit operation count of `faultReduce G verts F π'`. -/
def faultReduceSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) : ℕ :=
  faultReduceAuxSteps G verts F π' (F.card + 1) F

/-- Polynomial worst-case operation upper bound for `faultReduce` (`poly(|V|, |F|)`). -/
def faultReduceOpBound (nV nF : ℕ) : ℕ :=
  (nF + 2) * (2 * (bipartiteMatchOpBound nF nF +
    nF * nF * (12 * shortestPathOpBound nV + 1)) + nF * nF + 2)

lemma faultReduceOpBound_mono {nV₁ nV₂ nF₁ nF₂ : ℕ} (hV : nV₁ ≤ nV₂) (hF : nF₁ ≤ nF₂) :
    faultReduceOpBound nV₁ nF₁ ≤ faultReduceOpBound nV₂ nF₂ := by
  unfold faultReduceOpBound
  have hb := bipartiteMatchOpBound_mono hF hF
  have hs := shortestPathOpBound_mono hV
  have hm1 : nF₁ * nF₁ ≤ nF₂ * nF₂ := Nat.mul_le_mul hF hF
  have hm2 : nF₁ * nF₁ * (12 * shortestPathOpBound nV₁ + 1) ≤
      nF₂ * nF₂ * (12 * shortestPathOpBound nV₂ + 1) :=
    Nat.mul_le_mul hm1 (by omega)
  exact Nat.mul_le_mul (Nat.add_le_add_right hF 2) (by omega)

private lemma faultReduceAuxSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) :
    ∀ (fuel : ℕ) (F_i : Finset (Sym2 V)), F_i ⊆ F →
      faultReduceAuxSteps G verts F π' fuel F_i ≤
        (fuel + 1) * (2 * (bipartiteMatchOpBound F.card F.card +
          F.card * F.card * (12 * shortestPathOpBound verts.length + 1)) +
          F.card * F.card + 2)
  | 0, _, _ => by
    dsimp only [faultReduceAuxSteps]
    rw [Nat.zero_add, Nat.one_mul]
    omega
  | fuel + 1, F_i, hFiF => by
    have hcard_Fi : F_i.card ≤ F.card := Finset.card_le_card hFiF
    have hlenL : (sym2Sort F_i).length ≤ F.card := by
      rw [length_sym2Sort]; exact hcard_Fi
    have hlenR : (sym2Sort F).length = F.card := length_sym2Sort F
    dsimp only [faultReduceAuxSteps]
    have hmatchL : bipartiteMatchSteps (sym2Sort F_i) (sym2Sort F)
        (fun e e_b ↦ checkLeftBaseFault G verts F π' e_b e) ≤
        bipartiteMatchOpBound F.card F.card :=
      (bipartiteMatchSteps_le _ _ _).trans
        (bipartiteMatchOpBound_mono hlenL (le_of_eq hlenR))
    have hmatchR : bipartiteMatchSteps (sym2Sort F_i) (sym2Sort F)
        (fun e e_b ↦ checkRightBaseFault G verts F π' e_b e) ≤
        bipartiteMatchOpBound F.card F.card :=
      (bipartiteMatchSteps_le _ _ _).trans
        (bipartiteMatchOpBound_mono hlenL (le_of_eq hlenR))
    have hmul_Fi : F_i.card * F.card ≤ F.card * F.card := Nat.mul_le_mul_right _ hcard_Fi
    have hmul_cost : F_i.card * F.card * (12 * shortestPathOpBound verts.length + 1) ≤
        F.card * F.card * (12 * shortestPathOpBound verts.length + 1) :=
      Nat.mul_le_mul_right _ hmul_Fi
    rcases hmL : bipartiteMatchOrHall (sym2Sort F_i) (sym2Sort F)
        (fun e e_b ↦ checkLeftBaseFault G verts F π' e_b e) with
      _ | ⟨A, hAsL, _⟩
    · dsimp only
      rcases hmR : bipartiteMatchOrHall (sym2Sort F_i) (sym2Sort F)
          (fun e e_b ↦ checkRightBaseFault G verts F π' e_b e) with
        _ | ⟨A, hAsL, _⟩
      · dsimp only
        rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
        omega
      · dsimp only
        have hA_card : A.card ≤ F.card := by
          have h1 : A ⊆ F_i := (toFinset_sym2Sort F_i) ▸ hAsL
          exact (Finset.card_le_card h1).trans hcard_Fi
        have hFA : F.card * A.card ≤ F.card * F.card := Nat.mul_le_mul_left _ hA_card
        have hsub' : (F_i \ A) ∪ (F.filter fun e_b ↦
            ∃ e ∈ A, checkRightBaseFault G verts F π' e_b e = true) ⊆ F :=
          Finset.union_subset (Finset.sdiff_subset.trans hFiF) (Finset.filter_subset _ _)
        have hih := faultReduceAuxSteps_le G verts F π' fuel _ hsub'
        rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
        split_ifs <;> omega
    · dsimp only
      have hA_card : A.card ≤ F.card := by
        have h1 : A ⊆ F_i := (toFinset_sym2Sort F_i) ▸ hAsL
        exact (Finset.card_le_card h1).trans hcard_Fi
      have hFA : F.card * A.card ≤ F.card * F.card := Nat.mul_le_mul_left _ hA_card
      have hsub' : (F_i \ A) ∪ (F.filter fun e_b ↦
          ∃ e ∈ A, checkLeftBaseFault G verts F π' e_b e = true) ⊆ F :=
        Finset.union_subset (Finset.sdiff_subset.trans hFiF) (Finset.filter_subset _ _)
      have hih := faultReduceAuxSteps_le G verts F π' fuel _ hsub'
      rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
      split_ifs <;> omega

/-- Worst-case polynomial operation bound on `faultReduce` (`poly(|V|, |F|)`). -/
theorem faultReduceSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) :
    faultReduceSteps G verts F π' ≤ faultReduceOpBound verts.length F.card :=
  faultReduceAuxSteps_le G verts F π' (F.card + 1) F Finset.Subset.rfl

end FaultReduceAlg

section MainAlgorithm

private lemma single_edge_walk_no_shortcut {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 1) (w : G.Walk u v) : ¬ w.length < p.length := by
  intro hlt
  have hw0 : w.length = 0 := by omega
  cases w with
  | nil =>
    cases p with
    | nil => simp at hp
    | cons hadj p' =>
      cases p' with
      | nil => exact hadj.ne rfl
      | cons _ _ => simp at hp
  | cons _ _ => simp at hw0

private lemma faultReduce_single_edge_card_zero {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (p : G.Walk u v) (hp_len : p.length = 1)
    (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) p) :
    (faultReduce G verts F p).card = 0 := by
  obtain ⟨_, _, ⟨φ_L, _, hφ_base⟩, _⟩ :=
    faultReduce_spec G verts hverts F hF_edge p hrep
  by_contra hne
  have hpos : 0 < (faultReduce G verts F p).card := Nat.pos_of_ne_zero hne
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  obtain ⟨w, hshort, _⟩ := hφ_base ⟨e, he⟩
  exact single_edge_walk_no_shortcut p hp_len w hshort

private lemma faultReduce_walkSlice_congr {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    faultReduce G verts F (walkSlice π a₁ b₁) =
      faultReduce G verts F (walkSlice π a₂ b₂) := by
  subst ha hb; rfl

/-- Discrete binary search for an index `b ∈ [lo, hi]` such that
`(faultReduce G verts F (walkSlice π a b)).card ≤ budget` and either `b = π.length` or
`budget < (faultReduce G verts F (walkSlice π a (b + 1))).card`. -/
def binarySearchEndpoint {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (budget a : ℕ) : ℕ → ℕ → ℕ
  | lo, hi =>
    if hlt : lo < hi then
      let mid := (lo + hi + 1) / 2
      if (faultReduce G verts F (walkSlice π a mid)).card ≤ budget then
        binarySearchEndpoint G verts F π budget a mid hi
      else
        binarySearchEndpoint G verts F π budget a lo (mid - 1)
    else
      lo
termination_by lo hi => hi - lo

private lemma binarySearchEndpoint_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (budget a : ℕ) :
    ∀ lo hi : ℕ, lo ≤ hi → hi ≤ π.length →
      (faultReduce G verts F (walkSlice π a lo)).card ≤ budget →
      (hi = π.length ∨ budget < (faultReduce G verts F (walkSlice π a (hi + 1))).card) →
      let b := binarySearchEndpoint G verts F π budget a lo hi
      lo ≤ b ∧ b ≤ hi ∧
        (faultReduce G verts F (walkSlice π a b)).card ≤ budget ∧
        (b < π.length → budget < (faultReduce G verts F (walkSlice π a (b + 1))).card)
  | lo, hi, hle, hhi_len, hlo, hhi => by
    dsimp only
    by_cases hlt : lo < hi
    · have hmid_gt : lo < (lo + hi + 1) / 2 := by omega
      have hmid_le : (lo + hi + 1) / 2 ≤ hi := by omega
      by_cases hok : (faultReduce G verts F (walkSlice π a ((lo + hi + 1) / 2))).card ≤ budget
      · have hstep : binarySearchEndpoint G verts F π budget a lo hi =
            binarySearchEndpoint G verts F π budget a ((lo + hi + 1) / 2) hi := by
          rw [binarySearchEndpoint]
          simp only [hlt, ↓reduceDIte, hok, ↓reduceIte]
        have ih := binarySearchEndpoint_spec G verts F π budget a ((lo + hi + 1) / 2) hi
          hmid_le hhi_len hok hhi
        dsimp only at ih
        rw [hstep]
        exact ⟨le_trans hmid_gt.le ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      · have hstep : binarySearchEndpoint G verts F π budget a lo hi =
            binarySearchEndpoint G verts F π budget a lo ((lo + hi + 1) / 2 - 1) := by
          rw [binarySearchEndpoint]
          simp only [hlt, ↓reduceDIte, hok, ↓reduceIte]
        have hhi' : (lo + hi + 1) / 2 - 1 = π.length ∨
            budget <
              (faultReduce G verts F (walkSlice π a (((lo + hi + 1) / 2 - 1) + 1))).card :=
          Or.inr (by
            have heq : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
            rw [faultReduce_walkSlice_congr G verts F π rfl heq]
            omega)
        have ih := binarySearchEndpoint_spec G verts F π budget a lo ((lo + hi + 1) / 2 - 1)
          (by omega) (by omega) hlo hhi'
        dsimp only at ih
        rw [hstep]
        exact ⟨ih.1, ih.2.1.trans (by omega), ih.2.2.1, ih.2.2.2⟩
    · have heq : lo = hi := by omega
      have hstep : binarySearchEndpoint G verts F π budget a lo hi = lo := by
        rw [binarySearchEndpoint]
        simp only [hlt, ↓reduceDIte]
      rw [hstep]
      refine ⟨le_rfl, hle, hlo, fun hlt_len ↦ ?_⟩
      rcases hhi with h1 | h2
      · omega
      · rw [heq]; exact h2
termination_by lo hi => hi - lo

/-- Explicit step counter for `binarySearchEndpoint`, accounting for one `faultReduce` call
per binary-search probe. -/
def binarySearchEndpointSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (budget a : ℕ) : ℕ → ℕ → ℕ
  | lo, hi =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      let step := faultReduceSteps G verts F (walkSlice π a mid) + 1
      if (faultReduce G verts F (walkSlice π a mid)).card ≤ budget then
        step + binarySearchEndpointSteps G verts F π budget a mid hi
      else
        step + binarySearchEndpointSteps G verts F π budget a lo (mid - 1)
    else
      1
termination_by lo hi => hi - lo

private lemma log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    have hlt_b : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (lt_of_le_of_lt hab hlt_b))

private lemma binarySearchEndpointSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (budget a : ℕ) :
    ∀ lo hi : ℕ,
      binarySearchEndpointSteps G verts F π budget a lo hi ≤
        (Nat.log2 (hi - lo) + 2) * (faultReduceOpBound verts.length F.card + 1)
  | lo, hi => by
    rw [binarySearchEndpointSteps]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      by_cases h1 : hi - lo = 1
      · have hmid_eq : (lo + hi + 1) / 2 = hi := by omega
        have hsub_eq : (lo + hi + 1) / 2 - 1 = lo := by omega
        have hbase_r : binarySearchEndpointSteps G verts F π budget a hi hi = 1 := by
          rw [binarySearchEndpointSteps]; simp
        have hbase_l : binarySearchEndpointSteps G verts F π budget a lo lo = 1 := by
          rw [binarySearchEndpointSteps]; simp
        have hmul2 : 2 * (faultReduceOpBound verts.length F.card + 1) ≤
            (Nat.log2 (hi - lo) + 2) * (faultReduceOpBound verts.length F.card + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        split_ifs
        · rw [hmid_eq, hbase_r]
          have hstep' := faultReduceSteps_le G verts F (walkSlice π a hi)
          omega
        · rw [hsub_eq, hbase_l]
          have hstep' := faultReduceSteps_le G verts F (walkSlice π a ((lo + hi + 1) / 2))
          omega
      · have hmid_step := faultReduceSteps_le G verts F (walkSlice π a ((lo + hi + 1) / 2))
        have hge2 : 2 ≤ hi - lo := by omega
        have hlog : Nat.log2 ((hi - lo) / 2) + 1 = Nat.log2 (hi - lo) := by
          rw [Nat.log2_def (hi - lo)]
          simp only [hge2, ↓reduceIte]
        have hhalf1 : hi - (lo + hi + 1) / 2 ≤ (hi - lo) / 2 := by omega
        have hhalf2 : (lo + hi + 1) / 2 - 1 - lo ≤ (hi - lo) / 2 := by omega
        by_cases hok : (faultReduce G verts F (walkSlice π a ((lo + hi + 1) / 2))).card ≤ budget
        · simp only [hok, ↓reduceIte]
          have ih := binarySearchEndpointSteps_le G verts F π budget a ((lo + hi + 1) / 2) hi
          have hl1 : Nat.log2 (hi - (lo + hi + 1) / 2) + 1 ≤ Nat.log2 (hi - lo) :=
            (Nat.add_le_add_right (log2_mono hhalf1) 1).trans_eq hlog
          have hl2 : Nat.log2 (hi - (lo + hi + 1) / 2) + 2 ≤ Nat.log2 (hi - lo) + 1 := by omega
          have hmul := Nat.mul_le_mul_right (faultReduceOpBound verts.length F.card + 1) hl2
          rw [Nat.add_mul (Nat.log2 (hi - lo) + 1) 1, Nat.one_mul]
          omega
        · simp only [hok, ↓reduceIte]
          have ih := binarySearchEndpointSteps_le G verts F π budget a lo ((lo + hi + 1) / 2 - 1)
          have hl1 : Nat.log2 ((lo + hi + 1) / 2 - 1 - lo) + 1 ≤ Nat.log2 (hi - lo) :=
            (Nat.add_le_add_right (log2_mono hhalf2) 1).trans_eq hlog
          have hl2 : Nat.log2 ((lo + hi + 1) / 2 - 1 - lo) + 2 ≤ Nat.log2 (hi - lo) + 1 := by
            omega
          have hmul := Nat.mul_le_mul_right (faultReduceOpBound verts.length F.card + 1) hl2
          rw [Nat.add_mul (Nat.log2 (hi - lo) + 1) 1, Nat.one_mul]
          omega
    · simp only [hlt, ↓reduceIte]
      exact Nat.mul_pos (by omega) (Nat.succ_pos _)
termination_by lo hi => hi - lo

/-- Iterative boundary-generation loop for `\label{alg:computesubpaths}`, returning the strictly
increasing index list starting at `a` and ending at `π.length`. -/
def computeSubpathsAux {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (budget : ℕ) : ℕ → ℕ → List ℕ
  | 0, a => [a]
  | fuel + 1, a =>
    if a < π.length then
      let b := binarySearchEndpoint G verts F π budget a (a + 1) π.length
      a :: computeSubpathsAux G verts F π budget fuel b
    else
      [π.length]

/-- Index chain returned by `\label{alg:computesubpaths}` starting from `0`. -/
def computeSubpathsChain {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (k : ℕ) : List ℕ :=
  computeSubpathsAux G verts F π (F.card / k) π.length 0

private lemma getElem!_zero_of_head?_eq_some {l : List ℕ} {a : ℕ} (h : l.head? = some a) :
    l[0]! = a := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simpa using h

private lemma getElem!_last_of_getLast?_eq_some {l : List ℕ} {b : ℕ}
    (h : l.getLast? = some b) (hne : l.length ≥ 1) : l[l.length - 1]! = b := by
  rw [List.getLast?_eq_getElem?] at h
  have hlt : l.length - 1 < l.length := by omega
  rw [List.getElem?_eq_getElem hlt] at h
  have heq : l[l.length - 1] = b := Option.some.inj h
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp [heq]

private lemma computeSubpathsAux_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π : G.Walk s t) (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    (budget : ℕ) :
    ∀ (fuel a : ℕ), a ≤ π.length → π.length - a ≤ fuel →
      let L := computeSubpathsAux G verts F π budget fuel a
      L.head? = some a ∧ L.getLast? = some π.length ∧ L.length ≥ 1 ∧
      (∀ i, i + 1 < L.length → L[i]! < L[i + 1]!) ∧
      (∀ i, i + 1 < L.length →
        (faultReduce G verts F (walkSlice π L[i]! L[i + 1]!)).card ≤ budget) ∧
      (∀ i, i + 2 < L.length →
        budget < (faultReduce G verts F (walkSlice π L[i]! (L[i + 1]! + 1))).card)
  | 0, a, ha, hfuel => by
    have haeq : a = π.length := by omega
    subst haeq
    simp [computeSubpathsAux]
  | fuel + 1, a, ha, hfuel => by
    dsimp only
    by_cases hlt : a < π.length
    · have hsingle_len : (walkSlice π a (a + 1)).length = 1 := by
        rw [length_walkSlice π (Nat.le_succ a) hlt]
        omega
      have hsingle_rep : IsReplacementPathFor G (F : Set (Sym2 V)) (walkSlice π a (a + 1)) :=
        hrep.of_isSubwalk (walkSlice_isSubwalk π a (a + 1))
      have hlo : (faultReduce G verts F (walkSlice π a (a + 1))).card ≤ budget := by
        rw [faultReduce_single_edge_card_zero G verts hverts F hF_edge _ hsingle_len hsingle_rep]
        exact Nat.zero_le budget
      have hb := binarySearchEndpoint_spec G verts F π budget a (a + 1) π.length hlt le_rfl
        hlo (Or.inl rfl)
      set b := binarySearchEndpoint G verts F π budget a (a + 1) π.length
      have ih := computeSubpathsAux_spec G verts hverts F hF_edge π hrep budget fuel b
        hb.2.1 (by omega)
      set L' := computeSubpathsAux G verts F π budget fuel b
      have hL_eq : computeSubpathsAux G verts F π budget (fuel + 1) a = a :: L' := by
        rw [computeSubpathsAux]
        simp only [hlt, ↓reduceIte]
        rfl
      have hL'_ne : L' ≠ [] := by
        intro hemp
        have := ih.2.2.1
        rw [hemp] at this
        simp at this
      have hL'_0 : L'[0]! = b := getElem!_zero_of_head?_eq_some ih.1
      rw [hL_eq]
      refine ⟨rfl, ?_, by simp, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_of_ne_nil hL'_ne]
        exact ih.2.1
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, hL'_0]
          omega
        | succ j =>
          simp only [List.getElem!_cons_succ]
          exact ih.2.2.2.1 j (by simp at hi; omega)
      · intro i hi
        cases i with
        | zero =>
          have h0 : (a :: L')[0]! = a := rfl
          have h1 : (a :: L')[0 + 1]! = b := hL'_0
          rw [faultReduce_walkSlice_congr G verts F π h0 h1]
          exact hb.2.2.1
        | succ j =>
          have hj0 : (a :: L')[j + 1]! = L'[j]! := List.getElem!_cons_succ
          have hj1 : (a :: L')[j + 1 + 1]! = L'[j + 1]! := List.getElem!_cons_succ
          rw [faultReduce_walkSlice_congr G verts F π hj0 hj1]
          exact ih.2.2.2.2.1 j (by simp at hi; omega)
      · intro i hi
        cases i with
        | zero =>
          have h0 : (a :: L')[0]! = a := rfl
          have h1 : (a :: L')[0 + 1]! + 1 = b + 1 := congrArg (· + 1) hL'_0
          rw [faultReduce_walkSlice_congr G verts F π h0 h1]
          have hb_lt_len : b < π.length := by
            have hlt1 : L'[0]! < L'[1]! := ih.2.2.2.1 0 (by simp at hi; omega)
            have hlast : L'[L'.length - 1]! = π.length :=
              getElem!_last_of_getLast?_eq_some ih.2.1 ih.2.2.1
            have h1_lt : 1 ≤ L'.length - 1 := by simp at hi; omega
            have h12 : L'[1]! ≤ L'[L'.length - 1]! := by
              have hsub : ∀ p q, p ≤ q → q < L'.length → L'[p]! ≤ L'[q]! := by
                intro p q hpq hq
                induction q with
                | zero => rw [show p = 0 by omega]
                | succ r ih_r =>
                  by_cases hpr : p ≤ r
                  · exact (ih_r hpr (by omega)).trans (ih.2.2.2.1 r (by omega)).le
                  · have : p = r + 1 := by omega
                    subst this; exact le_rfl
              exact hsub 1 (L'.length - 1) h1_lt (by omega)
            rw [hlast] at h12
            omega
          exact hb.2.2.2 hb_lt_len
        | succ j =>
          have hj0 : (a :: L')[j + 1]! = L'[j]! := List.getElem!_cons_succ
          have hj1 : (a :: L')[j + 1 + 1]! + 1 = L'[j + 1]! + 1 :=
            congrArg (· + 1) List.getElem!_cons_succ
          rw [faultReduce_walkSlice_congr G verts F π hj0 hj1]
          exact ih.2.2.2.2.2 j (by simp at hi; omega)
    · have haeq : a = π.length := by omega
      subst haeq
      have hL_eq : computeSubpathsAux G verts F π budget (fuel + 1) π.length = [π.length] := by
        rw [computeSubpathsAux]
        simp only [hlt, ↓reduceIte]
      rw [hL_eq]
      simp

/-- Construct the contiguous `WalkPartition` of `π` from `computeSubpathsChain`, returning the
partition into `(F.card / k)`-fault replacement subpaths. -/
def computeSubpaths {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (k : ℕ) : WalkPartition G π :=
  let L := computeSubpathsChain G verts F π k
  if h : L.length ≥ 1 ∧ L[0]! = 0 ∧ L[L.length - 1]! = π.length ∧
      (∀ i < L.length - 1, L[i]! ≤ L[i + 1]!) then
    WalkPartition.ofChain π (L.length - 1) (fun i ↦ L[i]!) h.2.1 h.2.2.1 h.2.2.2
  else
    WalkPartition.ofChain π 1 (fun i ↦ if i = 0 then 0 else π.length) rfl rfl
      (fun _ _ ↦ by split_ifs <;> omega)

/-- Per-subpath fault set assigned to the `i`-th segment of `computeSubpaths`. -/
def computeSubpathsFaultSet {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (k i : ℕ) : Finset (Sym2 V) :=
  let L := computeSubpathsChain G verts F π k
  faultReduce G verts F (walkSlice π L[i]! L[i + 1]!)

/-- **Unweighted Algorithmic Restoration Lemma**: For `k ≥ 1` and a shortest walk `π` in `G \
F`, `computeSubpaths`
returns a partition of `π` into at most `8k + 1` subpaths, each a replacement shortest path
avoiding an explicit fault set `F_i ⊆ F` of size at most `F.card / k`. -/
theorem computeSubpaths_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π : G.Walk s t) (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {k : ℕ} (hk : 1 ≤ k) :
    let part := computeSubpaths G verts F π k
    let L := computeSubpathsChain G verts F π k
    part.length = L.length - 1 ∧
    part.length ≤ 8 * k + 1 ∧
    part.All (fun {_ _} sub ↦ IsFaultReplacementPath G (F.card / k) sub) ∧
    (∀ i, i < L.length - 1 →
      let F_i := computeSubpathsFaultSet G verts F π k i
      F_i ⊆ F ∧ F_i.card ≤ F.card / k ∧
        IsReplacementPathFor G (F_i : Set (Sym2 V)) (walkSlice π L[i]! L[i + 1]!)) := by
  dsimp only
  have haux := computeSubpathsAux_spec G verts hverts F hF_edge π hrep (F.card / k) π.length 0
    (Nat.zero_le _) le_rfl
  change (computeSubpathsChain G verts F π k).head? = some 0 ∧
      (computeSubpathsChain G verts F π k).getLast? = some π.length ∧
      (computeSubpathsChain G verts F π k).length ≥ 1 ∧
      (∀ i, i + 1 < (computeSubpathsChain G verts F π k).length →
        (computeSubpathsChain G verts F π k)[i]! <
          (computeSubpathsChain G verts F π k)[i + 1]!) ∧
      (∀ i, i + 1 < (computeSubpathsChain G verts F π k).length →
        (faultReduce G verts F (walkSlice π (computeSubpathsChain G verts F π k)[i]!
          (computeSubpathsChain G verts F π k)[i + 1]!)).card ≤ F.card / k) ∧
      (∀ i, i + 2 < (computeSubpathsChain G verts F π k).length →
        F.card / k < (faultReduce G verts F (walkSlice π
          (computeSubpathsChain G verts F π k)[i]!
          ((computeSubpathsChain G verts F π k)[i + 1]! + 1))).card) at haux
  have hL_len : (computeSubpathsChain G verts F π k).length ≥ 1 := haux.2.2.1
  have hL0 : (computeSubpathsChain G verts F π k)[0]! = 0 :=
    getElem!_zero_of_head?_eq_some haux.1
  have hL_last :
      (computeSubpathsChain G verts F π k)[(computeSubpathsChain G verts F π k).length - 1]! =
        π.length :=
    getElem!_last_of_getLast?_eq_some haux.2.1 hL_len
  have hstrict : ∀ i < (computeSubpathsChain G verts F π k).length - 1,
      (computeSubpathsChain G verts F π k)[i]! <
        (computeSubpathsChain G verts F π k)[i + 1]! :=
    fun i hi ↦ haux.2.2.2.1 i (by omega)
  have hmono : ∀ i < (computeSubpathsChain G verts F π k).length - 1,
      (computeSubpathsChain G verts F π k)[i]! ≤
        (computeSubpathsChain G verts F π k)[i + 1]! :=
    fun i hi ↦ (hstrict i hi).le
  have hcond : (computeSubpathsChain G verts F π k).length ≥ 1 ∧
      (computeSubpathsChain G verts F π k)[0]! = 0 ∧
      (computeSubpathsChain G verts F π k)[(computeSubpathsChain G verts F π k).length - 1]! =
        π.length ∧
      (∀ i < (computeSubpathsChain G verts F π k).length - 1,
        (computeSubpathsChain G verts F π k)[i]! ≤
          (computeSubpathsChain G verts F π k)[i + 1]!) :=
    ⟨hL_len, hL0, hL_last, hmono⟩
  have hq : (computeSubpathsChain G verts F π k).length - 1 ≤ 8 * k + 1 := by
    refine chain_upper_bound hk hrep hL_last hstrict ?_
    intro i hi
    let π'_i := walkSlice π (computeSubpathsChain G verts F π k)[i]!
      ((computeSubpathsChain G verts F π k)[i + 1]! + 1)
    have hrep_i : IsReplacementPathFor G (F : Set (Sym2 V)) π'_i :=
      hrep.of_isSubwalk (walkSlice_isSubwalk π _ _)
    obtain ⟨hFiF, hFi_rep, hL_inj, hR_inj⟩ :=
      faultReduce_spec G verts hverts F hF_edge π'_i hrep_i
    have hgt : F.card / k < (faultReduce G verts F π'_i).card :=
      haux.2.2.2.2.2 i (by omega)
    exact ⟨faultReduce G verts F π'_i, hFiF, by omega, hL_inj, hR_inj⟩
  have hseg : ∀ i, i < (computeSubpathsChain G verts F π k).length - 1 →
      IsFaultReplacementPath G (F.card / k) (walkSlice π
        (computeSubpathsChain G verts F π k)[i]!
        (computeSubpathsChain G verts F π k)[i + 1]!) := by
    intro i hi
    have hrep_i : IsReplacementPathFor G (F : Set (Sym2 V)) (walkSlice π
        (computeSubpathsChain G verts F π k)[i]!
        (computeSubpathsChain G verts F π k)[i + 1]!) :=
      hrep.of_isSubwalk (walkSlice_isSubwalk π _ _)
    obtain ⟨hFiF, hFi_rep, _, _⟩ :=
      faultReduce_spec G verts hverts F hF_edge _ hrep_i
    have hle := haux.2.2.2.2.1 i (by omega)
    exact ⟨computeSubpathsFaultSet G verts F π k i, hle,
      fun e he ↦ hF_edge e (hFiF he), hFi_rep⟩
  have hfaults : ∀ i, i < (computeSubpathsChain G verts F π k).length - 1 →
      let F_i := computeSubpathsFaultSet G verts F π k i
      F_i ⊆ F ∧ F_i.card ≤ F.card / k ∧
        IsReplacementPathFor G (F_i : Set (Sym2 V)) (walkSlice π
          (computeSubpathsChain G verts F π k)[i]!
          (computeSubpathsChain G verts F π k)[i + 1]!) := by
    intro i hi
    have hrep_i : IsReplacementPathFor G (F : Set (Sym2 V)) (walkSlice π
        (computeSubpathsChain G verts F π k)[i]!
        (computeSubpathsChain G verts F π k)[i + 1]!) :=
      hrep.of_isSubwalk (walkSlice_isSubwalk π _ _)
    obtain ⟨hFiF, hFi_rep, _, _⟩ :=
      faultReduce_spec G verts hverts F hF_edge _ hrep_i
    exact ⟨hFiF, haux.2.2.2.2.1 i (by omega), hFi_rep⟩
  dsimp only [computeSubpaths]
  split_ifs
  exact ⟨by rw [WalkPartition.length_ofChain], by rw [WalkPartition.length_ofChain]; exact hq,
    WalkPartition.all_ofChain π ((computeSubpathsChain G verts F π k).length - 1)
      (fun i ↦ (computeSubpathsChain G verts F π k)[i]!) hL0
      hL_last hmono _ hseg, hfaults⟩

/-- Explicit operation count of `computeSubpathsAux G verts F π budget fuel a`. -/
def computeSubpathsAuxSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (budget : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, a =>
    if a < π.length then
      let b := binarySearchEndpoint G verts F π budget a (a + 1) π.length
      binarySearchEndpointSteps G verts F π budget a (a + 1) π.length +
        computeSubpathsAuxSteps G verts F π budget fuel b
    else
      1

/-- Total explicit operation count of `computeSubpaths G verts F π k`. -/
def computeSubpathsSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {s t : V} (π : G.Walk s t) (k : ℕ) : ℕ :=
  computeSubpathsAuxSteps G verts F π (F.card / k) π.length 0

/-- Polynomial worst-case operation upper bound for `computeSubpaths`:
`O(n * log n * faultReduceOpBound(n, f))`, polynomial in `|V|` and `|F|` (since `π.length ≤ |V|`).
-/
def computeSubpathsOpBound (nV nF len : ℕ) : ℕ :=
  (len + 1) * ((Nat.log2 len + 2) * (faultReduceOpBound nV nF + 1) + 1)

private lemma computeSubpathsAuxSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π : G.Walk s t) (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    (budget : ℕ) :
    ∀ (fuel a : ℕ), a ≤ π.length →
      computeSubpathsAuxSteps G verts F π budget fuel a ≤
        (fuel + 1) * ((Nat.log2 π.length + 2) * (faultReduceOpBound verts.length F.card + 1) + 1)
  | 0, _, _ => by
    dsimp only [computeSubpathsAuxSteps]
    rw [Nat.zero_add, Nat.one_mul]
    omega
  | fuel + 1, a, ha => by
    dsimp only [computeSubpathsAuxSteps]
    split_ifs with hlt
    · have hsingle_len : (walkSlice π a (a + 1)).length = 1 := by
        rw [length_walkSlice π (Nat.le_succ a) hlt]
        omega
      have hsingle_rep : IsReplacementPathFor G (F : Set (Sym2 V)) (walkSlice π a (a + 1)) :=
        hrep.of_isSubwalk (walkSlice_isSubwalk π a (a + 1))
      have hlo : (faultReduce G verts F (walkSlice π a (a + 1))).card ≤ budget := by
        rw [faultReduce_single_edge_card_zero G verts hverts F hF_edge _ hsingle_len hsingle_rep]
        exact Nat.zero_le budget
      have hb := binarySearchEndpoint_spec G verts F π budget a (a + 1) π.length hlt le_rfl
        hlo (Or.inl rfl)
      have hbs_le := binarySearchEndpointSteps_le G verts F π budget a (a + 1) π.length
      have hlog_le : Nat.log2 (π.length - (a + 1)) ≤ Nat.log2 π.length :=
        log2_mono (Nat.sub_le _ _)
      have hbs_le' : binarySearchEndpointSteps G verts F π budget a (a + 1) π.length ≤
          (Nat.log2 π.length + 2) * (faultReduceOpBound verts.length F.card + 1) :=
        hbs_le.trans (Nat.mul_le_mul_right _ (by omega))
      set b := binarySearchEndpoint G verts F π budget a (a + 1) π.length
      have ih := computeSubpathsAuxSteps_le G verts hverts F hF_edge π hrep budget fuel b hb.2.1
      rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
      omega
    · rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
      omega

/-- Worst-case polynomial operation bound on `computeSubpaths`, polynomial in `|V|` and `|F|`
since every replacement path is simple (`π.length ≤ |V|`). -/
theorem computeSubpathsSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π : G.Walk s t) (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π) (k : ℕ) :
    computeSubpathsSteps G verts F π k ≤
      computeSubpathsOpBound verts.length F.card π.length :=
  computeSubpathsAuxSteps_le G verts hverts F hF_edge π hrep (F.card / k) π.length 0
    (Nat.zero_le _)

end MainAlgorithm

end

end Papers.arxiv_2309_07964
