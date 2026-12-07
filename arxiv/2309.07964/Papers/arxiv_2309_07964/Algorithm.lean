module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v2),
   https://arxiv.org/abs/2309.07964v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.LowerBound
public import Papers.arxiv_2309_07964.UnweightedAlg
public import Papers.arxiv_2309_07964.WeightedUpperBound

/-!
# Weighted Algorithmic Path Decomposition & Combined Main Results (`arXiv:2309.07964v2`, §1, §6)

Weighted polynomial-time path decomposition algorithm and the
combined main-theorem synthesis:
1. Weighted base-fault distance formula `weightedLeftBaseScore` in `WithTop ℝ` evaluated via
   `bellmanFordDist` (`weightedLeftBaseScore_lt_iff`, `checkWeightedLeftBaseFault`,
   `checkWeightedRightBaseFault`).
2. Weighted fault-set reduction `weightedFaultReduce` and correctness `weightedFaultReduce_spec`,
   with polynomial step bound `weightedFaultReduceSteps_le`.
3. Weighted subpath decomposition `weightedComputeSubpaths` via discrete binary search over
   maximal `(f / k)`-fault subpaths interleaved with single edges
   (`weightedComputeSubpaths_spec`), producing at most `8k + 1` subpaths and `8k` single edges
   in
   explicit polynomial time `weightedComputeSubpathsSteps_le`.
4. Combined statement `main_result` packaging both the `(8k + 1, f / k)` upper bound and the
   `(2k, ⌊f / k⌋ - 2)` lower bound of Theorem `\label{thm:intromain}`.

## Main declarations

- `Papers.arxiv_2309_07964.checkWeightedLeftBaseFault` and
  `Papers.arxiv_2309_07964.checkWeightedRightBaseFault`: weighted base-fault checks.
- `Papers.arxiv_2309_07964.weightedFaultReduce` and
  `Papers.arxiv_2309_07964.weightedFaultReduce_spec`: weighted `FaultReduce` subroutine.
- `Papers.arxiv_2309_07964.weightedComputeSubpaths` and
  `Papers.arxiv_2309_07964.weightedComputeSubpaths_spec`: polynomial-time weighted restoration
  algorithm.
- `Papers.arxiv_2309_07964.main_result` and `Papers.arxiv_2309_07964.main_result_nat`:
  combined unweighted multiplicative restoration theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v2`, Section 1 & 6):
- Section 1 `\label{thm:intromain}`: `main_result`, `main_result_nat`.
- Section 1.3 `\label{thm:intromainalgwtd}` & Section 6.2 (lines 871–872):
  `weightedFaultReduce`, `weightedFaultReduce_spec`, `weightedComputeSubpaths`,
  `weightedComputeSubpaths_spec`, `weightedComputeSubpathsSteps_le`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section WeightedBaseFaultFormula

private lemma splitWeightedWalkAtEdge {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) {e : Sym2 V}, e ∈ w.edges →
      ∃ (a b : V) (pref : G.Walk u a) (hadj : G.Adj a b) (suff : G.Walk b v),
        s(a, b) = e ∧ w = pref.append (Walk.cons hadj suff)
  | _, _, .nil, _, he => by simp at he
  | u, _, .cons (v := z) hadj w', e, he => by
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨u, z, Walk.nil, hadj, w', rfl, rfl⟩
    · obtain ⟨a, b, pref, hadj', suff, hab, hweq⟩ := splitWeightedWalkAtEdge w' he'
      refine ⟨a, b, Walk.cons hadj pref, hadj', suff, hab, ?_⟩
      rw [Walk.cons_append, hweq]

private lemma weightedFirstFault_unique_of_append {V : Type*} {G : SimpleGraph V}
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
  | _, _, _, _, _, _, .nil, _, _, .cons _ _, _, _, _, hs₁, hp₂, _, heq => by
    simp only [Walk.nil_append, Walk.cons_append, Walk.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    exact absurd hs₁ (hp₂ s(_, _) (by simp))
  | _, _, _, _, _, _, .cons _ _, _, _, .nil, _, _, hp₁, _, _, hs₂, heq => by
    simp only [Walk.nil_append, Walk.cons_append, Walk.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    exact absurd hs₂ (hp₁ s(_, _) (by simp))
  | _, _, _, _, _, _, .cons _ p₁', h₁, s₁, .cons _ p₂', h₂, s₂, hp₁, hs₁, hp₂, hs₂, heq => by
    simp only [Walk.cons_append, Walk.cons.injEq] at heq
    rcases heq with ⟨rfl, heq_tl⟩
    exact weightedFirstFault_unique_of_append F p₁' h₁ s₁ p₂' h₂ s₂
      (fun e he ↦ hp₁ e (by simp [he])) hs₁
      (fun e he ↦ hp₂ e (by simp [he])) hs₂ (eq_of_heq heq_tl)

private lemma weightedFirstFaultWalk_append_cons_of_avoid {V : Type*} {G : SimpleGraph V}
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {u a b v : V}
    (pref : G.Walk u a) (hadj : G.Adj a b) (suff : G.Walk b v)
    (hp : ∀ e' ∈ pref.edges, e' ∉ F) (hsab : s(a, b) ∈ F)
    (hne : ∃ e' ∈ (pref.append (Walk.cons hadj suff)).edges, e' ∈ F) :
    (weightedFirstFaultWalk F (pref.append (Walk.cons hadj suff)) hne).1 = s(a, b) := by
  rcases hres : weightedFirstFaultWalk F (pref.append (Walk.cons hadj suff)) hne with
    ⟨e0, a0, b0, pref0, hadj0, suff0, hab0, he0F, hp0, hweq⟩
  dsimp only
  rw [← hab0]
  exact (weightedFirstFault_unique_of_append F pref hadj suff pref0 hadj0 suff0
    hp hsab hp0 (hab0 ▸ he0F) hweq).symm

/-- Endpoint-ordered weighted base-fault score in `WithTop ℝ` when `e_b = e`. -/
noncomputable def weightedSameEdgeScore {V : Type*} (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t : V) (a b : V) : WithTop ℝ :=
  min (dGF s a + (w a b : WithTop ℝ) + dG b t) (dGF s b + (w b a : WithTop ℝ) + dG a t)

lemma weightedSameEdgeScore_symm {V : Type*} (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t a b : V) :
    weightedSameEdgeScore w dG dGF s t a b = weightedSameEdgeScore w dG dGF s t b a :=
  min_comm _ _

/-- Endpoint-ordered weighted base-fault score in `WithTop ℝ` when `e_b ≠ e`. -/
noncomputable def weightedDiffEdgeScore {V : Type*} (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t : V) (a b x y : V) : WithTop ℝ :=
  min
    (min (dGF s a + dG b x + dG y t + ((w a b + w x y : ℝ) : WithTop ℝ))
         (dGF s a + dG b y + dG x t + ((w a b + w y x : ℝ) : WithTop ℝ)))
    (min (dGF s b + dG a x + dG y t + ((w b a + w x y : ℝ) : WithTop ℝ))
         (dGF s b + dG a y + dG x t + ((w b a + w y x : ℝ) : WithTop ℝ)))

lemma weightedDiffEdgeScore_symm_fst {V : Type*} (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t a b x y : V) :
    weightedDiffEdgeScore w dG dGF s t a b x y = weightedDiffEdgeScore w dG dGF s t b a x y :=
  min_comm _ _

lemma weightedDiffEdgeScore_symm_snd {V : Type*} (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t a b x y : V) :
    weightedDiffEdgeScore w dG dGF s t a b x y = weightedDiffEdgeScore w dG dGF s t a b y x := by
  simp only [weightedDiffEdgeScore]
  rw [min_comm (dGF s a + dG b x + dG y t + ((w a b + w x y : ℝ) : WithTop ℝ)),
    min_comm (dGF s b + dG a x + dG y t + ((w b a + w x y : ℝ) : WithTop ℝ))]

/-- Symmetric weighted base-fault distance formula `d_w(s, t \mid e_b \leadsto e)` in
`WithTop ℝ`. -/
noncomputable def weightedLeftBaseScore {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t : V) (e_b e : Sym2 V) : WithTop ℝ :=
  if e_b = e then
    e_b.lift ⟨weightedSameEdgeScore w dG dGF s t, weightedSameEdgeScore_symm w dG dGF s t⟩
  else
    Sym2.lift₂ ⟨weightedDiffEdgeScore w dG dGF s t, fun a b x y ↦
      ⟨weightedDiffEdgeScore_symm_fst w dG dGF s t a b x y,
       weightedDiffEdgeScore_symm_snd w dG dGF s t a b x y⟩⟩ e_b e

private lemma weightedLeftBaseScore_mk_eq {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t a b : V) :
    weightedLeftBaseScore w dG dGF s t s(a, b) s(a, b) =
      weightedSameEdgeScore w dG dGF s t a b := by
  simp [weightedLeftBaseScore]

private lemma weightedLeftBaseScore_mk_ne {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (dG dGF : V → V → WithTop ℝ) (s t a b x y : V) (hne : s(a, b) ≠ s(x, y)) :
    weightedLeftBaseScore w dG dGF s t s(a, b) s(x, y) =
      weightedDiffEdgeScore w dG dGF s t a b x y := by
  simp [weightedLeftBaseScore, hne]

/-- Exactness of `weightedLeftBaseScore` evaluated with `bellmanFordDist` under nonnegative edge
weights: `weightedLeftBaseScore ... < (π'.weight w : WithTop ℝ) ↔ IsWeightedLeftBaseFault`. -/
theorem weightedLeftBaseScore_lt_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π' : G.Walk s t) {e_b e : Sym2 V} (hebF : e_b ∈ F) (heF : e ∈ F) :
    weightedLeftBaseScore w (fun u v ↦ bellmanFordDist verts (adjGraphBool G) w u v)
      (fun u v ↦ bellmanFordDist verts (adjDelBool G F) w u v) s t e_b e <
        (π'.weight w : WithTop ℝ) ↔
      IsWeightedLeftBaseFault G w F π' e_b e := by
  let dG := fun u v ↦ bellmanFordDist verts (adjGraphBool G) w u v
  let dGF := fun u v ↦ bellmanFordDist verts (adjDelBool G F) w u v
  have hdG_le : ∀ {u v : V} (p : G.Walk u v), dG u v ≤ (p.weight w : WithTop ℝ) := by
    intro u v p
    rw [show dG u v = (G.weightedDist w u v : WithTop ℝ) from
      bellmanFordDist_eq_weightedDist_of_reachable verts hverts (adjGraphBool G) w hw_nonneg
        (adjGraphBool_iff G) ⟨p⟩]
    exact WithTop.coe_le_coe.mpr (G.weightedDist_le_weight hw_nonneg p)
  have hdGF_le : ∀ {u v : V} (p : (G.deleteEdges (F : Set (Sym2 V))).Walk u v),
      dGF u v ≤ (p.weight w : WithTop ℝ) := by
    intro u v p
    have hw_del : ∀ ⦃x y : V⦄, (G.deleteEdges (F : Set (Sym2 V))).Adj x y → 0 ≤ w x y :=
      fun _ _ h ↦ hw_nonneg (G.deleteEdges_le _ h)
    rw [show dGF u v = ((G.deleteEdges (F : Set (Sym2 V))).weightedDist w u v : WithTop ℝ) from
      bellmanFordDist_eq_weightedDist_of_reachable verts hverts (adjDelBool G F) w hw_del
        (adjDelBool_iff G F) ⟨p⟩]
    exact WithTop.coe_le_coe.mpr
      ((G.deleteEdges (F : Set (Sym2 V))).weightedDist_le_weight hw_del p)
  have he_adj : ∀ a b : V, s(a, b) ∈ F → G.Adj a b := fun a b hmem ↦ by
    have hes := hF_edge s(a, b) hmem
    simpa [SimpleGraph.mem_edgeSet] using hes
  constructor
  · intro hlt
    have build_same : ∀ a b : V, s(a, b) = e_b → e_b = e →
        dGF s a + (w a b : WithTop ℝ) + dG b t < (π'.weight w : WithTop ℝ) →
        IsWeightedLeftBaseFault G w F π' e_b e := by
      intro a b hab heq hterm
      have hadj_ab : G.Adj a b := he_adj a b (hab ▸ hebF)
      obtain ⟨r1, hr1⟩ : ∃ r1 : ℝ, dGF s a = r1 := by
        cases h1 : dGF s a with
        | top => rw [h1] at hterm; simp at hterm
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨r3, hr3⟩ : ∃ r3 : ℝ, dG b t = r3 := by
        cases h3 : dG b t with
        | top => rw [h3] at hterm; simp at hterm
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨p1, hp1⟩ := exists_walk_of_bellmanFordDist_eq_coe verts hverts (adjDelBool G F) w
        (fun u v h ↦ (adjDelBool_iff G F u v).mp h) hr1
      obtain ⟨p3, hp3⟩ := exists_walk_of_bellmanFordDist_eq_coe verts hverts (adjGraphBool G) w
        (fun u v h ↦ (adjGraphBool_iff G u v).mp h) hr3
      let p1' := walkOfDeleteEdges (F : Set (Sym2 V)) p1
      let q : G.Walk s t := p1'.append (Walk.cons hadj_ab p3)
      have hwt_q : q.weight w < π'.weight w := by
        rw [hr1, hr3, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hterm
        have hweq : q.weight w = r1 + w a b + r3 := by
          simp [q, p1', Walk.weight_append, Walk.weight_cons, hp1, hp3]
          ring
        linarith
      have he_mem : e ∈ q.edges := by rw [← heq, ← hab]; simp [q]
      have hne : ∃ e' ∈ q.edges, e' ∈ F := ⟨e, he_mem, heF⟩
      rw [isWeightedLeftBaseFault_iff_dec]
      refine ⟨q, hwt_q, he_mem, hne, ?_⟩
      rw [← hab]
      exact weightedFirstFaultWalk_append_cons_of_avoid F p1' hadj_ab p3
        (walkOfDeleteEdges_avoids (F : Set (Sym2 V)) p1) (hab ▸ hebF) hne
    have build_diff : ∀ a b x y : V, s(a, b) = e_b → s(x, y) = e →
        dGF s a + dG b x + dG y t + ((w a b + w x y : ℝ) : WithTop ℝ) <
          (π'.weight w : WithTop ℝ) →
        IsWeightedLeftBaseFault G w F π' e_b e := by
      intro a b x y hab hxy hterm
      have hadj_ab : G.Adj a b := he_adj a b (hab ▸ hebF)
      have hadj_xy : G.Adj x y := he_adj x y (hxy ▸ heF)
      obtain ⟨r1, hr1⟩ : ∃ r1 : ℝ, dGF s a = r1 := by
        cases h1 : dGF s a with
        | top => rw [h1] at hterm; simp at hterm
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨r2, hr2⟩ : ∃ r2 : ℝ, dG b x = r2 := by
        cases h2 : dG b x with
        | top => rw [h2] at hterm; simp at hterm
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨r3, hr3⟩ : ∃ r3 : ℝ, dG y t = r3 := by
        cases h3 : dG y t with
        | top => rw [h3] at hterm; simp at hterm
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨p1, hp1⟩ := exists_walk_of_bellmanFordDist_eq_coe verts hverts (adjDelBool G F) w
        (fun u v h ↦ (adjDelBool_iff G F u v).mp h) hr1
      obtain ⟨p2, hp2⟩ := exists_walk_of_bellmanFordDist_eq_coe verts hverts (adjGraphBool G) w
        (fun u v h ↦ (adjGraphBool_iff G u v).mp h) hr2
      obtain ⟨p3, hp3⟩ := exists_walk_of_bellmanFordDist_eq_coe verts hverts (adjGraphBool G) w
        (fun u v h ↦ (adjGraphBool_iff G u v).mp h) hr3
      let p1' := walkOfDeleteEdges (F : Set (Sym2 V)) p1
      let q : G.Walk s t := p1'.append (Walk.cons hadj_ab (p2.append (Walk.cons hadj_xy p3)))
      have hwt_q : q.weight w < π'.weight w := by
        rw [hr1, hr2, hr3, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
          WithTop.coe_lt_coe] at hterm
        have hweq : q.weight w = r1 + r2 + r3 + (w a b + w x y) := by
          simp [q, p1', Walk.weight_append, Walk.weight_cons, hp1, hp2, hp3]
          ring
        linarith
      have he_mem : e ∈ q.edges := by rw [← hxy]; simp [q]
      have hne : ∃ e' ∈ q.edges, e' ∈ F := ⟨e, he_mem, heF⟩
      rw [isWeightedLeftBaseFault_iff_dec]
      refine ⟨q, hwt_q, he_mem, hne, ?_⟩
      rw [← hab]
      exact weightedFirstFaultWalk_append_cons_of_avoid F p1' hadj_ab _
        (walkOfDeleteEdges_avoids (F : Set (Sym2 V)) p1) (hab ▸ hebF) hne
    by_cases heq : e_b = e
    · induction e_b using Sym2.ind with
      | _ a b =>
        subst heq
        rw [weightedLeftBaseScore_mk_eq, weightedSameEdgeScore, min_lt_iff] at hlt
        rcases hlt with h1 | h2
        · exact build_same a b rfl rfl h1
        · exact build_same b a Sym2.eq_swap rfl h2
    · induction e_b using Sym2.ind with
      | _ a b =>
        induction e using Sym2.ind with
        | _ x y =>
          rw [weightedLeftBaseScore_mk_ne _ _ _ _ _ _ _ _ _ heq, weightedDiffEdgeScore] at hlt
          simp only [min_lt_iff] at hlt
          rcases hlt with (h1 | h2) | (h3 | h4)
          · exact build_diff a b x y rfl rfl h1
          · exact build_diff a b y x rfl Sym2.eq_swap h2
          · exact build_diff b a x y Sym2.eq_swap rfl h3
          · exact build_diff b a y x Sym2.eq_swap Sym2.eq_swap h4
  · intro hbase
    obtain ⟨q, hshort, he_q, hne, hfst⟩ := (isWeightedLeftBaseFault_iff_dec F π' e_b e).mp hbase
    rcases hres : weightedFirstFaultWalk F q hne with
      ⟨e0, a, b, pref, hadj_ab, suff, hab, he0F, havoid, hweq⟩
    rw [hres] at hfst
    dsimp only at hfst
    subst hfst
    have hpref_ed : dGF s a ≤ (pref.weight w : WithTop ℝ) := by
      have h := hdGF_le (walkToDeleteEdges (F : Set (Sym2 V)) pref
        fun e' he' hmem ↦ havoid e' he' hmem)
      rwa [weight_walkToDeleteEdges] at h
    have hwt_q : pref.weight w + w a b + suff.weight w = q.weight w := by
      have := congrArg (Walk.weight w) hweq
      rw [Walk.weight_append, Walk.weight_cons] at this
      linarith
    by_cases heq : e0 = e
    · subst heq
      rw [← hab, weightedLeftBaseScore_mk_eq, weightedSameEdgeScore]
      have hsuff_ed : dG b t ≤ (suff.weight w : WithTop ℝ) := hdG_le suff
      refine lt_of_le_of_lt (min_le_left _ _) ?_
      have hsum : dGF s a + (w a b : WithTop ℝ) + dG b t ≤ (q.weight w : WithTop ℝ) := by
        calc dGF s a + (w a b : WithTop ℝ) + dG b t
            ≤ (pref.weight w : WithTop ℝ) + (w a b : WithTop ℝ) +
                (suff.weight w : WithTop ℝ) :=
              add_le_add (add_le_add hpref_ed le_rfl) hsuff_ed
          _ = (q.weight w : WithTop ℝ) := by
              rw [← WithTop.coe_add, ← WithTop.coe_add, hwt_q]
      exact lt_of_le_of_lt hsum (WithTop.coe_lt_coe.mpr hshort)
    · have he_suff : e ∈ suff.edges := by
        rw [hweq, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he_q
        rcases he_q with hp | rfl | hs
        · exact absurd heF (havoid e hp)
        · exact absurd hab.symm heq
        · exact hs
      obtain ⟨x, y, mid, _, tail, hxy, hsuff_eq⟩ := splitWeightedWalkAtEdge suff he_suff
      have hwt_suff : mid.weight w + w x y + tail.weight w = suff.weight w := by
        have := congrArg (Walk.weight w) hsuff_eq
        rw [Walk.weight_append, Walk.weight_cons] at this
        linarith
      have hmid_ed : dG b x ≤ (mid.weight w : WithTop ℝ) := hdG_le mid
      have htail_ed : dG y t ≤ (tail.weight w : WithTop ℝ) := hdG_le tail
      have hsum : dGF s a + dG b x + dG y t + ((w a b + w x y : ℝ) : WithTop ℝ) ≤
          (q.weight w : WithTop ℝ) := by
        calc dGF s a + dG b x + dG y t + ((w a b + w x y : ℝ) : WithTop ℝ)
            ≤ (pref.weight w : WithTop ℝ) + (mid.weight w : WithTop ℝ) +
                (tail.weight w : WithTop ℝ) + ((w a b + w x y : ℝ) : WithTop ℝ) :=
              add_le_add (add_le_add (add_le_add hpref_ed hmid_ed) htail_ed) le_rfl
          _ = (q.weight w : WithTop ℝ) := by
              rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add]
              exact congrArg WithTop.some (by linarith)
      have hbound : dGF s a + dG b x + dG y t + ((w a b + w x y : ℝ) : WithTop ℝ) <
          (π'.weight w : WithTop ℝ) :=
        lt_of_le_of_lt hsum (WithTop.coe_lt_coe.mpr hshort)
      rw [← hab, ← hxy,
        weightedLeftBaseScore_mk_ne _ _ _ _ _ _ _ _ _ (by rw [hab, hxy]; exact heq),
        weightedDiffEdgeScore]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hbound

/-- Weighted Boolean base-fault check (left) along `π'`. -/
noncomputable def checkWeightedLeftBaseFault {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) : Bool := by
  classical
  exact decide
    (weightedLeftBaseScore w (fun a b ↦ bellmanFordDist verts (adjGraphBool G) w a b)
      (fun a b ↦ bellmanFordDist verts (adjDelBool G F) w a b) u v e_b e <
      (π'.weight w : WithTop ℝ))

/-- Weighted Boolean base-fault check (right) along `π'`. -/
noncomputable def checkWeightedRightBaseFault {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) : Bool :=
  checkWeightedLeftBaseFault G w verts F π'.reverse e_b e

lemma checkWeightedLeftBaseFault_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (verts : List V) (hverts : ∀ v : V, v ∈ verts) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) {e_b e : Sym2 V} (hebF : e_b ∈ F) (heF : e ∈ F) :
    checkWeightedLeftBaseFault G w verts F π' e_b e = true ↔
      IsWeightedLeftBaseFault G w F π' e_b e := by
  classical
  unfold checkWeightedLeftBaseFault
  rw [decide_eq_true_eq]
  exact weightedLeftBaseScore_lt_iff hw_nonneg verts hverts F hF_edge π' hebF heF

lemma checkWeightedRightBaseFault_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (verts : List V) (hverts : ∀ v : V, v ∈ verts) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) {e_b e : Sym2 V} (hebF : e_b ∈ F) (heF : e ∈ F) :
    checkWeightedRightBaseFault G w verts F π' e_b e = true ↔
      IsWeightedRightBaseFault G w F π' e_b e :=
  checkWeightedLeftBaseFault_iff hw_nonneg verts hverts F hF_edge π'.reverse hebF heF

end WeightedBaseFaultFormula

section WeightedFaultReduceAndComputeSubpaths

/-- Iterative weighted fault-set reduction loop (`\label{alg:faultreduce}` in weighted graphs). -/
noncomputable def weightedFaultReduceAux {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) :
    ℕ → Finset (Sym2 V) → Finset (Sym2 V)
  | 0, F_i => F_i
  | fuel + 1, F_i =>
    let adjL : Sym2 V → Sym2 V → Bool :=
      fun e e_b ↦ checkWeightedLeftBaseFault G w verts F π' e_b e
    let adjR : Sym2 V → Sym2 V → Bool :=
      fun e e_b ↦ checkWeightedRightBaseFault G w verts F π' e_b e
    let sL := sym2Sort F_i
    let sR := sym2Sort F
    match bipartiteMatchOrHall sL sR adjL with
    | Sum.inr ⟨A, _⟩ =>
      let B := F.filter fun e_b ↦ ∃ e ∈ A, adjL e e_b = true
      let F_i' := (F_i \ A) ∪ B
      if F_i'.card < F_i.card then weightedFaultReduceAux G w verts F π' fuel F_i' else F_i
    | Sum.inl _ =>
      match bipartiteMatchOrHall sL sR adjR with
      | Sum.inr ⟨A, _⟩ =>
        let B := F.filter fun e_b ↦ ∃ e ∈ A, adjR e e_b = true
        let F_i' := (F_i \ A) ∪ B
        if F_i'.card < F_i.card then weightedFaultReduceAux G w verts F π' fuel F_i' else F_i
      | Sum.inl _ => F_i

/-- **Weighted FaultReduce Subroutine**: reduces `F_i := F` until `F_i` admits saturating left and
right weighted base-fault injections into `F`. -/
noncomputable def weightedFaultReduce {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) : Finset (Sym2 V) :=
  weightedFaultReduceAux G w verts F π' (F.card + 1) F

private lemma weighted_sdiff_union_card_lt {α : Type*} [DecidableEq α] (F_i A B : Finset α)
    (hAFi : A ⊆ F_i) (hB_lt : B.card < A.card) : ((F_i \ A) ∪ B).card < F_i.card := by
  have h1 := Finset.card_union_le (F_i \ A) B
  rw [Finset.card_sdiff_of_subset hAFi] at h1
  have h2 : A.card ≤ F_i.card := Finset.card_le_card hAFi
  omega

private lemma weightedFaultReduceAux_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F) :
    ∀ (fuel : ℕ) (F_i : Finset (Sym2 V)), F_i ⊆ F → F_i.card < fuel →
      IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) π' →
      let F_out := weightedFaultReduceAux G w verts F π' fuel F_i
      F_out ⊆ F ∧ IsWeightedReplacementPathFor G w (F_out : Set (Sym2 V)) π' ∧
        (∃ φ_L : F_out → F, Function.Injective φ_L ∧
          ∀ e : F_out, IsWeightedLeftBaseFault G w F π' (φ_L e).1 e.1) ∧
        (∃ φ_R : F_out → F, Function.Injective φ_R ∧
          ∀ e : F_out, IsWeightedRightBaseFault G w F π' (φ_R e).1 e.1)
  | 0, _, _, hlt, _ => False.elim (by omega)
  | fuel + 1, F_i, hFiF, hlt, hrep => by
    dsimp only
    let adjL : Sym2 V → Sym2 V → Bool :=
      fun e e_b ↦ checkWeightedLeftBaseFault G w verts F π' e_b e
    let adjR : Sym2 V → Sym2 V → Bool :=
      fun e e_b ↦ checkWeightedRightBaseFault G w verts F π' e_b e
    let sL := sym2Sort F_i
    let sR := sym2Sort F
    have hsL : sL.toFinset = F_i := toFinset_sym2Sort F_i
    have hsR : sR.toFinset = F := toFinset_sym2Sort F
    rcases hmL : bipartiteMatchOrHall sL sR adjL with
      ⟨fL, hfL_inj, hfL_adj⟩ | ⟨A, hAsL, hhall⟩
    · rcases hmR : bipartiteMatchOrHall sL sR adjR with
        ⟨fR, hfR_inj, hfR_adj⟩ | ⟨A, hAsL, hhall⟩
      · have hF_eq : weightedFaultReduceAux G w verts F π' (fuel + 1) F_i = F_i := by
          rw [weightedFaultReduceAux]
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
            exact (checkWeightedLeftBaseFault_iff hw_nonneg verts hverts F hF_edge π'
              (castR _).2 (hFiF e.2)).mp hadj
        · let castL : F_i → sL.toFinset := fun e ↦ ⟨e.1, hsL.symm ▸ e.2⟩
          let castR : sR.toFinset → F := fun b ↦ ⟨b.1, hsR ▸ b.2⟩
          refine ⟨fun e ↦ castR (fR (castL e)), ?_, fun e ↦ ?_⟩
          · intro e₁ e₂ heq
            have heq1 : (fR (castL e₁)).1 = (fR (castL e₂)).1 :=
              congrArg (fun x : F ↦ x.1) heq
            have heq2 : castL e₁ = castL e₂ := hfR_inj (Subtype.ext heq1)
            exact Subtype.ext (congrArg (fun x : sL.toFinset ↦ x.1) heq2)
          · have hadj := hfR_adj (castL e)
            exact (checkWeightedRightBaseFault_iff hw_nonneg verts hverts F hF_edge π'
              (castR _).2 (hFiF e.2)).mp hadj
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
          exact weighted_sdiff_union_card_lt F_i A _ hAFi hhall
        have hF_eq : weightedFaultReduceAux G w verts F π' (fuel + 1) F_i =
            weightedFaultReduceAux G w verts F π' fuel ((F_i \ A) ∪ B) := by
          rw [weightedFaultReduceAux]
          dsimp only
          rw [hmL]
          dsimp only
          rw [hmR]
          dsimp only
          change (if ((F_i \ A) ∪ B).card < F_i.card then
            weightedFaultReduceAux G w verts F π' fuel ((F_i \ A) ∪ B) else F_i) = _
          simp only [hcard_lt, ↓reduceIte]
        rw [hF_eq]
        have hrep' :
            IsWeightedReplacementPathFor G w (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V))
              π' := by
          refine weighted_hall_reduce_valid_right G w hw_symm F F_i A B hFiF hBF π' havoid hrep ?_
          intro e heA e_b hebF hbase
          refine Finset.mem_filter.mpr ⟨hebF, e, heA, ?_⟩
          exact (checkWeightedRightBaseFault_iff hw_nonneg verts hverts F hF_edge π' hebF
            (hFiF (hAFi heA))).mpr hbase
        exact weightedFaultReduceAux_spec G hw_nonneg hw_symm verts hverts F hF_edge π' havoid
          fuel ((F_i \ A) ∪ B) (Finset.union_subset (Finset.sdiff_subset.trans hFiF) hBF)
          (by omega) hrep'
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
        exact weighted_sdiff_union_card_lt F_i A _ hAFi hhall
      have hF_eq : weightedFaultReduceAux G w verts F π' (fuel + 1) F_i =
          weightedFaultReduceAux G w verts F π' fuel ((F_i \ A) ∪ B) := by
        rw [weightedFaultReduceAux]
        dsimp only
        rw [hmL]
        dsimp only
        change (if ((F_i \ A) ∪ B).card < F_i.card then
          weightedFaultReduceAux G w verts F π' fuel ((F_i \ A) ∪ B) else F_i) = _
        simp only [hcard_lt, ↓reduceIte]
      rw [hF_eq]
      have hrep' :
          IsWeightedReplacementPathFor G w (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V))
            π' := by
        refine weighted_hall_reduce_valid_left G w F F_i A B hFiF hBF π' havoid hrep ?_
        intro e heA e_b hebF hbase
        refine Finset.mem_filter.mpr ⟨hebF, e, heA, ?_⟩
        exact (checkWeightedLeftBaseFault_iff hw_nonneg verts hverts F hF_edge π' hebF
          (hFiF (hAFi heA))).mpr hbase
      exact weightedFaultReduceAux_spec G hw_nonneg hw_symm verts hverts F hF_edge π' havoid
        fuel ((F_i \ A) ∪ B) (Finset.union_subset (Finset.sdiff_subset.trans hFiF) hBF)
        (by omega) hrep'

/-- **Weighted FaultReduce Correctness**: given a weighted shortest walk `π'` in `G \ F`,
`weightedFaultReduce` returns `F_i ⊆ F` for which `π'` is a weighted shortest walk in `G \ F_i`
and admits saturating left and right weighted base-fault injections into `F`. -/
theorem weightedFaultReduce_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (π' : G.Walk u v) (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π') :
    let F_i := weightedFaultReduce G w verts F π'
    F_i ⊆ F ∧ IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) π' ∧
      (∃ φ_L : F_i → F, Function.Injective φ_L ∧
        ∀ e : F_i, IsWeightedLeftBaseFault G w F π' (φ_L e).1 e.1) ∧
      (∃ φ_R : F_i → F, Function.Injective φ_R ∧
        ∀ e : F_i, IsWeightedRightBaseFault G w F π' (φ_R e).1 e.1) :=
  weightedFaultReduceAux_spec G hw_nonneg hw_symm verts hverts F hF_edge π' hrep.1
    (F.card + 1) F Finset.Subset.rfl (Nat.lt_succ_self _) hrep

/-- Explicit operation count of `weightedFaultReduceAux`. -/
noncomputable def weightedFaultReduceAuxSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) : ℕ → Finset (Sym2 V) → ℕ
  | 0, _ => 1
  | fuel + 1, F_i =>
    let adjL : Sym2 V → Sym2 V → Bool :=
      fun e e_b ↦ checkWeightedLeftBaseFault G w verts F π' e_b e
    let adjR : Sym2 V → Sym2 V → Bool :=
      fun e e_b ↦ checkWeightedRightBaseFault G w verts F π' e_b e
    let sL := sym2Sort F_i
    let sR := sym2Sort F
    let costL := bipartiteMatchSteps sL sR adjL +
      F_i.card * F.card * (12 * shortestPathOpBound verts.length + 1)
    match bipartiteMatchOrHall sL sR adjL with
    | Sum.inr ⟨A, _⟩ =>
      let B := F.filter fun e_b ↦ ∃ e ∈ A, adjL e e_b = true
      let F_i' := (F_i \ A) ∪ B
      costL + F.card * A.card + 1 +
        if F_i'.card < F_i.card then weightedFaultReduceAuxSteps G w verts F π' fuel F_i' else 1
    | Sum.inl _ =>
      let costR := bipartiteMatchSteps sL sR adjR +
        F_i.card * F.card * (12 * shortestPathOpBound verts.length + 1)
      match bipartiteMatchOrHall sL sR adjR with
      | Sum.inr ⟨A, _⟩ =>
        let B := F.filter fun e_b ↦ ∃ e ∈ A, adjR e e_b = true
        let F_i' := (F_i \ A) ∪ B
        costL + costR + F.card * A.card + 1 +
          if F_i'.card < F_i.card then weightedFaultReduceAuxSteps G w verts F π' fuel F_i' else 1
      | Sum.inl _ => costL + costR + 1

/-- Total explicit operation count of `weightedFaultReduce`. -/
noncomputable def weightedFaultReduceSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) : ℕ :=
  weightedFaultReduceAuxSteps G w verts F π' (F.card + 1) F

private lemma weightedFaultReduceAuxSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) :
    ∀ (fuel : ℕ) (F_i : Finset (Sym2 V)), F_i ⊆ F →
      weightedFaultReduceAuxSteps G w verts F π' fuel F_i ≤
        (fuel + 1) * (2 * (bipartiteMatchOpBound F.card F.card +
          F.card * F.card * (12 * shortestPathOpBound verts.length + 1)) +
          F.card * F.card + 2)
  | 0, _, _ => by
    dsimp only [weightedFaultReduceAuxSteps]
    rw [Nat.zero_add, Nat.one_mul]
    omega
  | fuel + 1, F_i, hFiF => by
    have hcard_Fi : F_i.card ≤ F.card := Finset.card_le_card hFiF
    have hlenL : (sym2Sort F_i).length ≤ F.card := by
      rw [length_sym2Sort]; exact hcard_Fi
    have hlenR : (sym2Sort F).length = F.card := length_sym2Sort F
    dsimp only [weightedFaultReduceAuxSteps]
    have hmatchL : bipartiteMatchSteps (sym2Sort F_i) (sym2Sort F)
        (fun e e_b ↦ checkWeightedLeftBaseFault G w verts F π' e_b e) ≤
        bipartiteMatchOpBound F.card F.card :=
      (bipartiteMatchSteps_le _ _ _).trans
        (bipartiteMatchOpBound_mono hlenL (le_of_eq hlenR))
    have hmatchR : bipartiteMatchSteps (sym2Sort F_i) (sym2Sort F)
        (fun e e_b ↦ checkWeightedRightBaseFault G w verts F π' e_b e) ≤
        bipartiteMatchOpBound F.card F.card :=
      (bipartiteMatchSteps_le _ _ _).trans
        (bipartiteMatchOpBound_mono hlenL (le_of_eq hlenR))
    have hmul_Fi : F_i.card * F.card ≤ F.card * F.card := Nat.mul_le_mul_right _ hcard_Fi
    have hmul_cost : F_i.card * F.card * (12 * shortestPathOpBound verts.length + 1) ≤
        F.card * F.card * (12 * shortestPathOpBound verts.length + 1) :=
      Nat.mul_le_mul_right _ hmul_Fi
    rcases hmL : bipartiteMatchOrHall (sym2Sort F_i) (sym2Sort F)
        (fun e e_b ↦ checkWeightedLeftBaseFault G w verts F π' e_b e) with
      _ | ⟨A, hAsL, _⟩
    · dsimp only
      rcases hmR : bipartiteMatchOrHall (sym2Sort F_i) (sym2Sort F)
          (fun e e_b ↦ checkWeightedRightBaseFault G w verts F π' e_b e) with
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
            ∃ e ∈ A, checkWeightedRightBaseFault G w verts F π' e_b e = true) ⊆ F :=
          Finset.union_subset (Finset.sdiff_subset.trans hFiF) (Finset.filter_subset _ _)
        have hih := weightedFaultReduceAuxSteps_le G w verts F π' fuel _ hsub'
        rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
        split_ifs <;> omega
    · dsimp only
      have hA_card : A.card ≤ F.card := by
        have h1 : A ⊆ F_i := (toFinset_sym2Sort F_i) ▸ hAsL
        exact (Finset.card_le_card h1).trans hcard_Fi
      have hFA : F.card * A.card ≤ F.card * F.card := Nat.mul_le_mul_left _ hA_card
      have hsub' : (F_i \ A) ∪ (F.filter fun e_b ↦
          ∃ e ∈ A, checkWeightedLeftBaseFault G w verts F π' e_b e = true) ⊆ F :=
        Finset.union_subset (Finset.sdiff_subset.trans hFiF) (Finset.filter_subset _ _)
      have hih := weightedFaultReduceAuxSteps_le G w verts F π' fuel _ hsub'
      rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
      split_ifs <;> omega

/-- Polynomial worst-case operation bound on `weightedFaultReduce` (`poly(|V|, |F|)`). -/
theorem weightedFaultReduceSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) :
    weightedFaultReduceSteps G w verts F π' ≤ faultReduceOpBound verts.length F.card :=
  weightedFaultReduceAuxSteps_le G w verts F π' (F.card + 1) F Finset.Subset.rfl

private lemma weightedFaultReduce_zero_len_card_zero {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {u v : V} (p : G.Walk u v) (hp_len : p.length = 0)
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) p) :
    (weightedFaultReduce G w verts F p).card = 0 := by
  obtain ⟨_, _, ⟨φ_L, _, hφ_base⟩, _⟩ :=
    weightedFaultReduce_spec G hw_nonneg hw_symm verts hverts F hF_edge p hrep
  by_contra hne
  have hpos : 0 < (weightedFaultReduce G w verts F p).card := Nat.pos_of_ne_zero hne
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  obtain ⟨q, hshort, _⟩ := (isWeightedLeftBaseFault_iff_dec F p _ e).mp (hφ_base ⟨e, he⟩)
  have hp_wt0 : p.weight w = 0 := by
    cases p with
    | nil => simp
    | cons _ _ => simp at hp_len
  have hq_nn : 0 ≤ q.weight w := q.weight_nonneg hw_nonneg
  linarith

private lemma weightedFaultReduce_walkSlice_congr {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    weightedFaultReduce G w verts F (walkSlice π a₁ b₁) =
      weightedFaultReduce G w verts F (walkSlice π a₂ b₂) := by
  subst ha hb; rfl

/-- Discrete binary search for an index `b ∈ [lo, hi]` such that
`(weightedFaultReduce G w verts F (walkSlice π a b)).card ≤ budget` and either `b = π.length` or
`budget < (weightedFaultReduce G w verts F (walkSlice π a (b + 1))).card`. -/
noncomputable def weightedBinarySearchEndpoint {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (budget a : ℕ) : ℕ → ℕ → ℕ
  | lo, hi =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      if (weightedFaultReduce G w verts F (walkSlice π a mid)).card ≤ budget then
        weightedBinarySearchEndpoint G w verts F π budget a mid hi
      else
        weightedBinarySearchEndpoint G w verts F π budget a lo (mid - 1)
    else
      lo
termination_by lo hi => hi - lo

private lemma weightedBinarySearchEndpoint_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (budget a : ℕ) :
    ∀ lo hi : ℕ, lo ≤ hi → hi ≤ π.length →
      (weightedFaultReduce G w verts F (walkSlice π a lo)).card ≤ budget →
      (hi = π.length ∨
        budget < (weightedFaultReduce G w verts F (walkSlice π a (hi + 1))).card) →
      let b := weightedBinarySearchEndpoint G w verts F π budget a lo hi
      lo ≤ b ∧ b ≤ hi ∧
        (weightedFaultReduce G w verts F (walkSlice π a b)).card ≤ budget ∧
        (b < π.length →
          budget < (weightedFaultReduce G w verts F (walkSlice π a (b + 1))).card)
  | lo, hi, hle, hhi_len, hlo, hhi => by
    dsimp only
    by_cases hlt : lo < hi
    · have hmid_gt : lo < (lo + hi + 1) / 2 := by omega
      have hmid_le : (lo + hi + 1) / 2 ≤ hi := by omega
      by_cases hok :
          (weightedFaultReduce G w verts F (walkSlice π a ((lo + hi + 1) / 2))).card ≤ budget
      · have hstep : weightedBinarySearchEndpoint G w verts F π budget a lo hi =
            weightedBinarySearchEndpoint G w verts F π budget a ((lo + hi + 1) / 2) hi := by
          rw [weightedBinarySearchEndpoint]
          simp only [hlt, ↓reduceIte, hok]
        have ih := weightedBinarySearchEndpoint_spec G w verts F π budget a
          ((lo + hi + 1) / 2) hi hmid_le hhi_len hok hhi
        dsimp only at ih
        rw [hstep]
        exact ⟨le_trans hmid_gt.le ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      · have hstep : weightedBinarySearchEndpoint G w verts F π budget a lo hi =
            weightedBinarySearchEndpoint G w verts F π budget a lo ((lo + hi + 1) / 2 - 1) := by
          rw [weightedBinarySearchEndpoint]
          simp only [hlt, ↓reduceIte, hok]
        have hhi' : (lo + hi + 1) / 2 - 1 = π.length ∨
            budget < (weightedFaultReduce G w verts F
              (walkSlice π a (((lo + hi + 1) / 2 - 1) + 1))).card :=
          Or.inr (by
            have heq : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
            rw [weightedFaultReduce_walkSlice_congr G w verts F π rfl heq]
            omega)
        have ih := weightedBinarySearchEndpoint_spec G w verts F π budget a lo
          ((lo + hi + 1) / 2 - 1) (by omega) (by omega) hlo hhi'
        dsimp only at ih
        rw [hstep]
        exact ⟨ih.1, ih.2.1.trans (by omega), ih.2.2.1, ih.2.2.2⟩
    · have heq : lo = hi := by omega
      have hstep : weightedBinarySearchEndpoint G w verts F π budget a lo hi = lo := by
        rw [weightedBinarySearchEndpoint]
        simp only [hlt, ↓reduceIte]
      rw [hstep]
      refine ⟨le_rfl, hle, hlo, fun hlt_len ↦ ?_⟩
      rcases hhi with h1 | h2
      · omega
      · rw [heq]; exact h2
termination_by lo hi => hi - lo

/-- Explicit step counter for `weightedBinarySearchEndpoint`. -/
noncomputable def weightedBinarySearchEndpointSteps {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t)
    (budget a : ℕ) : ℕ → ℕ → ℕ
  | lo, hi =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      let step := weightedFaultReduceSteps G w verts F (walkSlice π a mid) + 1
      if (weightedFaultReduce G w verts F (walkSlice π a mid)).card ≤ budget then
        step + weightedBinarySearchEndpointSteps G w verts F π budget a mid hi
      else
        step + weightedBinarySearchEndpointSteps G w verts F π budget a lo (mid - 1)
    else
      1
termination_by lo hi => hi - lo

private lemma wlog2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    have hlt_b : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (lt_of_le_of_lt hab hlt_b))

private lemma weightedBinarySearchEndpointSteps_le {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (budget a : ℕ) :
    ∀ lo hi : ℕ,
      weightedBinarySearchEndpointSteps G w verts F π budget a lo hi ≤
        (Nat.log2 (hi - lo) + 2) * (faultReduceOpBound verts.length F.card + 1)
  | lo, hi => by
    rw [weightedBinarySearchEndpointSteps]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      by_cases h1 : hi - lo = 1
      · have hmid_eq : (lo + hi + 1) / 2 = hi := by omega
        have hsub_eq : (lo + hi + 1) / 2 - 1 = lo := by omega
        have hbase_r :
            weightedBinarySearchEndpointSteps G w verts F π budget a hi hi = 1 := by
          rw [weightedBinarySearchEndpointSteps]; simp
        have hbase_l :
            weightedBinarySearchEndpointSteps G w verts F π budget a lo lo = 1 := by
          rw [weightedBinarySearchEndpointSteps]; simp
        have hmul2 : 2 * (faultReduceOpBound verts.length F.card + 1) ≤
            (Nat.log2 (hi - lo) + 2) * (faultReduceOpBound verts.length F.card + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        split_ifs
        · rw [hmid_eq, hbase_r]
          have hstep' := weightedFaultReduceSteps_le G w verts F (walkSlice π a hi)
          omega
        · rw [hsub_eq, hbase_l]
          have hstep' := weightedFaultReduceSteps_le G w verts F
            (walkSlice π a ((lo + hi + 1) / 2))
          omega
      · have hmid_step := weightedFaultReduceSteps_le G w verts F
          (walkSlice π a ((lo + hi + 1) / 2))
        have hge2 : 2 ≤ hi - lo := by omega
        have hlog : Nat.log2 ((hi - lo) / 2) + 1 = Nat.log2 (hi - lo) := by
          rw [Nat.log2_def (hi - lo)]
          simp only [hge2, ↓reduceIte]
        have hhalf1 : hi - (lo + hi + 1) / 2 ≤ (hi - lo) / 2 := by omega
        have hhalf2 : (lo + hi + 1) / 2 - 1 - lo ≤ (hi - lo) / 2 := by omega
        by_cases hok :
            (weightedFaultReduce G w verts F (walkSlice π a ((lo + hi + 1) / 2))).card ≤ budget
        · simp only [hok, ↓reduceIte]
          have ih := weightedBinarySearchEndpointSteps_le G w verts F π budget a
            ((lo + hi + 1) / 2) hi
          have hl1 : Nat.log2 (hi - (lo + hi + 1) / 2) + 1 ≤ Nat.log2 (hi - lo) :=
            (Nat.add_le_add_right (wlog2_mono hhalf1) 1).trans_eq hlog
          have hl2 : Nat.log2 (hi - (lo + hi + 1) / 2) + 2 ≤ Nat.log2 (hi - lo) + 1 := by omega
          have hmul := Nat.mul_le_mul_right (faultReduceOpBound verts.length F.card + 1) hl2
          rw [Nat.add_mul (Nat.log2 (hi - lo) + 1) 1, Nat.one_mul]
          omega
        · simp only [hok, ↓reduceIte]
          have ih := weightedBinarySearchEndpointSteps_le G w verts F π budget a lo
            ((lo + hi + 1) / 2 - 1)
          have hl1 : Nat.log2 ((lo + hi + 1) / 2 - 1 - lo) + 1 ≤ Nat.log2 (hi - lo) :=
            (Nat.add_le_add_right (wlog2_mono hhalf2) 1).trans_eq hlog
          have hl2 : Nat.log2 ((lo + hi + 1) / 2 - 1 - lo) + 2 ≤ Nat.log2 (hi - lo) + 1 := by
            omega
          have hmul := Nat.mul_le_mul_right (faultReduceOpBound verts.length F.card + 1) hl2
          rw [Nat.add_mul (Nat.log2 (hi - lo) + 1) 1, Nat.one_mul]
          omega
    · simp only [hlt, ↓reduceIte]
      exact Nat.mul_pos (by omega) (Nat.succ_pos _)
termination_by lo hi => hi - lo

/-- Iterative boundary-generation loop for weighted `ComputeSubpaths`: at current vertex index
`a`, binary searches for the furthest
`b ∈ [a, π.length]` certified by `weightedFaultReduce` to use at most `budget` faults; if
`b = π.length` we finish, otherwise `b + 1 ≤ π.length` becomes the next subpath start after
interweaving the single edge `(b, b + 1)`. -/
noncomputable def weightedComputeSubpathsAux {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (budget : ℕ) : ℕ → ℕ → List ℕ
  | 0, a => [a]
  | fuel + 1, a =>
    let b := weightedBinarySearchEndpoint G w verts F π budget a a π.length
    if b < π.length then
      a :: weightedComputeSubpathsAux G w verts F π budget fuel (b + 1)
    else
      [a]

/-- Strictly increasing start-index list `c_0 < c_1 < ... < c_m ≤ π.length` produced by weighted
`ComputeSubpaths` (`m = L.length - 1`). -/
noncomputable def weightedComputeSubpathsChain {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (k : ℕ) : List ℕ :=
  weightedComputeSubpathsAux G w verts F π (F.card / k) (π.length + 1) 0

private lemma w_getElem!_zero_of_head?_eq_some {l : List ℕ} {a : ℕ} (h : l.head? = some a) :
    l[0]! = a := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simpa using h

private lemma weightedComputeSubpathsAux_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π : G.Walk s t) (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π)
    (budget : ℕ) :
    ∀ (fuel a : ℕ), a ≤ π.length → π.length + 1 - a ≤ fuel →
      let L := weightedComputeSubpathsAux G w verts F π budget fuel a
      L.head? = some a ∧ L.length ≥ 1 ∧ L[L.length - 1]! ≤ π.length ∧
      (∀ i, i + 1 < L.length → L[i]! < L[i + 1]!) ∧
      (∀ i, i + 1 < L.length →
        (weightedFaultReduce G w verts F (walkSlice π L[i]! (L[i + 1]! - 1))).card ≤ budget) ∧
      (∀ i, i + 1 < L.length →
        budget < (weightedFaultReduce G w verts F (walkSlice π L[i]! L[i + 1]!)).card) ∧
      (weightedFaultReduce G w verts F (walkSlice π L[L.length - 1]! π.length)).card ≤ budget
  | 0, _, _, hfuel => False.elim (by omega)
  | fuel + 1, a, ha, hfuel => by
    dsimp only
    have hzero_len : (walkSlice π a a).length = 0 := by
      rw [length_walkSlice π le_rfl ha]
      omega
    have hzero_rep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) (walkSlice π a a) :=
      hrep.of_isSubwalk hw_nonneg (walkSlice_isSubwalk π a a)
    have hlo : (weightedFaultReduce G w verts F (walkSlice π a a)).card ≤ budget := by
      rw [weightedFaultReduce_zero_len_card_zero G hw_nonneg hw_symm verts hverts F hF_edge
        _ hzero_len hzero_rep]
      exact Nat.zero_le budget
    have hb := weightedBinarySearchEndpoint_spec G w verts F π budget a a π.length
      ha le_rfl hlo (Or.inl rfl)
    set b := weightedBinarySearchEndpoint G w verts F π budget a a π.length
    by_cases hlt : b < π.length
    · have ih := weightedComputeSubpathsAux_spec G hw_nonneg hw_symm verts hverts F hF_edge
        π hrep budget fuel (b + 1) (by omega) (by omega)
      set L' := weightedComputeSubpathsAux G w verts F π budget fuel (b + 1)
      have hL_eq : weightedComputeSubpathsAux G w verts F π budget (fuel + 1) a = a :: L' := by
        dsimp only [weightedComputeSubpathsAux]
        change (if b < π.length then a :: L' else [a]) = a :: L'
        simp only [hlt, ↓reduceIte]
      have hL'_0 : L'[0]! = b + 1 := w_getElem!_zero_of_head?_eq_some ih.1
      have hL'_len : L'.length ≥ 1 := ih.2.1
      have hlast_idx : (a :: L')[(a :: L').length - 1]! = L'[L'.length - 1]! := by
        have hsub : (a :: L').length - 1 = (L'.length - 1) + 1 := by simp; omega
        rw [hsub, List.getElem!_cons_succ]
      rw [hL_eq]
      refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlast_idx]
        exact ih.2.2.1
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
          have h1 : (a :: L')[0 + 1]! - 1 = b := by
            simp only [List.getElem!_cons_succ, hL'_0]
            omega
          rw [weightedFaultReduce_walkSlice_congr G w verts F π h0 h1]
          exact hb.2.2.1
        | succ j =>
          have hj0 : (a :: L')[j + 1]! = L'[j]! := List.getElem!_cons_succ
          have hj1 : (a :: L')[j + 1 + 1]! - 1 = L'[j + 1]! - 1 :=
            congrArg (· - 1) List.getElem!_cons_succ
          rw [weightedFaultReduce_walkSlice_congr G w verts F π hj0 hj1]
          exact ih.2.2.2.2.1 j (by simp at hi; omega)
      · intro i hi
        cases i with
        | zero =>
          have h0 : (a :: L')[0]! = a := rfl
          have h1 : (a :: L')[0 + 1]! = b + 1 := hL'_0
          rw [weightedFaultReduce_walkSlice_congr G w verts F π h0 h1]
          exact hb.2.2.2 hlt
        | succ j =>
          have hj0 : (a :: L')[j + 1]! = L'[j]! := List.getElem!_cons_succ
          have hj1 : (a :: L')[j + 1 + 1]! = L'[j + 1]! := List.getElem!_cons_succ
          rw [weightedFaultReduce_walkSlice_congr G w verts F π hj0 hj1]
          exact ih.2.2.2.2.2.1 j (by simp at hi; omega)
      · rw [weightedFaultReduce_walkSlice_congr G w verts F π hlast_idx rfl]
        exact ih.2.2.2.2.2.2
    · have hbeq : b = π.length := by omega
      have hL_eq : weightedComputeSubpathsAux G w verts F π budget (fuel + 1) a = [a] := by
        dsimp only [weightedComputeSubpathsAux]
        change (if b < π.length then
          a :: weightedComputeSubpathsAux G w verts F π budget fuel (b + 1) else [a]) = [a]
        simp only [hlt, ↓reduceIte]
      rw [hL_eq]
      refine ⟨rfl, by simp, by simp [ha], ?_, ?_, ?_, ?_⟩
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · have h0 : ([a] : List ℕ)[([a] : List ℕ).length - 1]! = a := rfl
        rw [weightedFaultReduce_walkSlice_congr G w verts F π h0 hbeq.symm]
        exact hb.2.2.1

/-- Construct the alternating `InterleavedWalkPartition` of `π` from
`weightedComputeSubpathsChain`. -/
noncomputable def weightedComputeSubpaths {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (k : ℕ) :
    InterleavedWalkPartition G π :=
  let L := weightedComputeSubpathsChain G w verts F π k
  if h : L.length ≥ 1 ∧ L[0]! = 0 ∧ L[L.length - 1]! ≤ π.length ∧
      (∀ i < L.length - 1, L[i]! < L[i + 1]!) then
    InterleavedWalkPartition.ofChain π (L.length - 1) (fun i ↦ L[i]!) h.2.1 h.2.2.1 h.2.2.2
  else
    InterleavedWalkPartition.single π

/-- Fault set assigned to the `i`-th subpath of `weightedComputeSubpaths` (`0 ≤ i < L.length`). -/
noncomputable def weightedComputeSubpathsFaultSet {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (k i : ℕ) : Finset (Sym2 V) :=
  let L := weightedComputeSubpathsChain G w verts F π k
  if i + 1 < L.length then
    weightedFaultReduce G w verts F (walkSlice π L[i]! (L[i + 1]! - 1))
  else
    weightedFaultReduce G w verts F (walkSlice π L[L.length - 1]! π.length)

/-- **Weighted Algorithmic Restoration Lemma**: For `k ≥ 1`,
nonnegative symmetric edge weights `w`, and a weighted shortest walk `π` in `G \ F`,
`weightedComputeSubpaths` produces an alternating partition of `π` into at most `8k + 1` subpaths
and `8k` single edges, accompanied by explicit fault sets `F_i ⊆ F` of size at most `F.card / k`
certifying every subpath in the partition. -/
theorem weightedComputeSubpaths_spec {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] (hF_edge : ∀ e' ∈ F, e' ∈ G.edgeSet)
    {s t : V} (π : G.Walk s t)
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π) {k : ℕ} (hk : 1 ≤ k) :
    let ipart := weightedComputeSubpaths G w verts F π k
    let L := weightedComputeSubpathsChain G w verts F π k
    ipart.numSubpaths = L.length ∧
    ipart.numSingleEdges = L.length - 1 ∧
    ipart.numSubpaths ≤ 8 * k + 1 ∧
    ipart.numSingleEdges ≤ 8 * k ∧
    ipart.AllSubpaths (fun {_ _} sub ↦ IsWeightedFaultReplacementPath G w (F.card / k) sub) ∧
    (∀ i, i + 1 < L.length →
      let F_i := weightedComputeSubpathsFaultSet G w verts F π k i
      F_i ⊆ F ∧ F_i.card ≤ F.card / k ∧
        IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V))
          (walkSlice π L[i]! (L[i + 1]! - 1))) ∧
    (let F_last := weightedComputeSubpathsFaultSet G w verts F π k (L.length - 1);
      F_last ⊆ F ∧ F_last.card ≤ F.card / k ∧
        IsWeightedReplacementPathFor G w (F_last : Set (Sym2 V))
          (walkSlice π L[L.length - 1]! π.length)) := by
  dsimp only
  have haux := weightedComputeSubpathsAux_spec G hw_nonneg hw_symm verts hverts F hF_edge π hrep
    (F.card / k) (π.length + 1) 0 (Nat.zero_le _) (by omega)
  change (weightedComputeSubpathsChain G w verts F π k).head? = some 0 ∧
      (weightedComputeSubpathsChain G w verts F π k).length ≥ 1 ∧
      (weightedComputeSubpathsChain G w verts F π k)[
        (weightedComputeSubpathsChain G w verts F π k).length - 1]! ≤ π.length ∧
      (∀ i, i + 1 < (weightedComputeSubpathsChain G w verts F π k).length →
        (weightedComputeSubpathsChain G w verts F π k)[i]! <
          (weightedComputeSubpathsChain G w verts F π k)[i + 1]!) ∧
      (∀ i, i + 1 < (weightedComputeSubpathsChain G w verts F π k).length →
        (weightedFaultReduce G w verts F (walkSlice π
          (weightedComputeSubpathsChain G w verts F π k)[i]!
          ((weightedComputeSubpathsChain G w verts F π k)[i + 1]! - 1))).card ≤ F.card / k) ∧
      (∀ i, i + 1 < (weightedComputeSubpathsChain G w verts F π k).length →
        F.card / k < (weightedFaultReduce G w verts F (walkSlice π
          (weightedComputeSubpathsChain G w verts F π k)[i]!
          (weightedComputeSubpathsChain G w verts F π k)[i + 1]!)).card) ∧
      (weightedFaultReduce G w verts F (walkSlice π
        (weightedComputeSubpathsChain G w verts F π k)[
          (weightedComputeSubpathsChain G w verts F π k).length - 1]!
        π.length)).card ≤ F.card / k at haux
  have hL_len : (weightedComputeSubpathsChain G w verts F π k).length ≥ 1 := haux.2.1
  have hL0 : (weightedComputeSubpathsChain G w verts F π k)[0]! = 0 :=
    w_getElem!_zero_of_head?_eq_some haux.1
  have hL_last :
      (weightedComputeSubpathsChain G w verts F π k)[
        (weightedComputeSubpathsChain G w verts F π k).length - 1]! ≤ π.length :=
    haux.2.2.1
  have hstrict : ∀ i < (weightedComputeSubpathsChain G w verts F π k).length - 1,
      (weightedComputeSubpathsChain G w verts F π k)[i]! <
        (weightedComputeSubpathsChain G w verts F π k)[i + 1]! :=
    fun i hi ↦ haux.2.2.2.1 i (by omega)
  have hcond : (weightedComputeSubpathsChain G w verts F π k).length ≥ 1 ∧
      (weightedComputeSubpathsChain G w verts F π k)[0]! = 0 ∧
      (weightedComputeSubpathsChain G w verts F π k)[
        (weightedComputeSubpathsChain G w verts F π k).length - 1]! ≤ π.length ∧
      (∀ i < (weightedComputeSubpathsChain G w verts F π k).length - 1,
        (weightedComputeSubpathsChain G w verts F π k)[i]! <
          (weightedComputeSubpathsChain G w verts F π k)[i + 1]!) :=
    ⟨hL_len, hL0, hL_last, hstrict⟩
  have hm_le : (weightedComputeSubpathsChain G w verts F π k).length - 1 ≤ 8 * k := by
    refine weighted_chain_upper_bound hw_nonneg hw_symm hk hrep hstrict ?_
    intro i hi
    let π'_i := walkSlice π (weightedComputeSubpathsChain G w verts F π k)[i]!
      (weightedComputeSubpathsChain G w verts F π k)[i + 1]!
    have hrep_i : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π'_i :=
      hrep.of_isSubwalk hw_nonneg (walkSlice_isSubwalk π _ _)
    obtain ⟨hFiF, _, hL_inj, hR_inj⟩ :=
      weightedFaultReduce_spec G hw_nonneg hw_symm verts hverts F hF_edge π'_i hrep_i
    have hgt : F.card / k < (weightedFaultReduce G w verts F π'_i).card :=
      haux.2.2.2.2.2.1 i (by omega)
    exact ⟨weightedFaultReduce G w verts F π'_i, hFiF, by omega, hL_inj, hR_inj⟩
  have hmid_faults : ∀ i, i + 1 < (weightedComputeSubpathsChain G w verts F π k).length →
      let F_i := weightedComputeSubpathsFaultSet G w verts F π k i
      F_i ⊆ F ∧ F_i.card ≤ F.card / k ∧
        IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) (walkSlice π
          (weightedComputeSubpathsChain G w verts F π k)[i]!
          ((weightedComputeSubpathsChain G w verts F π k)[i + 1]! - 1)) := by
    intro i hi
    dsimp only [weightedComputeSubpathsFaultSet]
    simp only [hi, ↓reduceIte]
    have hrep_i : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) (walkSlice π
        (weightedComputeSubpathsChain G w verts F π k)[i]!
        ((weightedComputeSubpathsChain G w verts F π k)[i + 1]! - 1)) :=
      hrep.of_isSubwalk hw_nonneg (walkSlice_isSubwalk π _ _)
    obtain ⟨hFiF, hFi_rep, _, _⟩ :=
      weightedFaultReduce_spec G hw_nonneg hw_symm verts hverts F hF_edge _ hrep_i
    exact ⟨hFiF, haux.2.2.2.2.1 i hi, hFi_rep⟩
  have hlast_faults :
      let F_last := weightedComputeSubpathsFaultSet G w verts F π k
        ((weightedComputeSubpathsChain G w verts F π k).length - 1)
      F_last ⊆ F ∧ F_last.card ≤ F.card / k ∧
        IsWeightedReplacementPathFor G w (F_last : Set (Sym2 V)) (walkSlice π
          (weightedComputeSubpathsChain G w verts F π k)[
            (weightedComputeSubpathsChain G w verts F π k).length - 1]!
          π.length) := by
    dsimp only [weightedComputeSubpathsFaultSet]
    have hnot_lt : ¬ ((weightedComputeSubpathsChain G w verts F π k).length - 1 + 1 <
        (weightedComputeSubpathsChain G w verts F π k).length) := by omega
    simp only [hnot_lt, ↓reduceIte]
    have hrep_last : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) (walkSlice π
        (weightedComputeSubpathsChain G w verts F π k)[
          (weightedComputeSubpathsChain G w verts F π k).length - 1]!
        π.length) :=
      hrep.of_isSubwalk hw_nonneg (walkSlice_isSubwalk π _ _)
    obtain ⟨hFiF, hFi_rep, _, _⟩ :=
      weightedFaultReduce_spec G hw_nonneg hw_symm verts hverts F hF_edge _ hrep_last
    exact ⟨hFiF, haux.2.2.2.2.2.2, hFi_rep⟩
  have hmid_seg : ∀ i < (weightedComputeSubpathsChain G w verts F π k).length - 1,
      IsWeightedFaultReplacementPath G w (F.card / k) (walkSlice π
        (weightedComputeSubpathsChain G w verts F π k)[i]!
        ((weightedComputeSubpathsChain G w verts F π k)[i + 1]! - 1)) := by
    intro i hi
    obtain ⟨_, hcard, hrep_i⟩ := hmid_faults i (by omega)
    exact ⟨_, hcard, hrep_i⟩
  have hlast_seg : IsWeightedFaultReplacementPath G w (F.card / k) (walkSlice π
      (weightedComputeSubpathsChain G w verts F π k)[
        (weightedComputeSubpathsChain G w verts F π k).length - 1]!
      π.length) :=
    ⟨_, hlast_faults.2.1, hlast_faults.2.2⟩
  dsimp only [weightedComputeSubpaths]
  split_ifs
  refine ⟨?_, ?_, ?_, ?_, ?_, hmid_faults, hlast_faults⟩
  · rw [InterleavedWalkPartition.numSubpaths_ofChain]; omega
  · rw [InterleavedWalkPartition.numSingleEdges_ofChain]
  · rw [InterleavedWalkPartition.numSubpaths_ofChain]; omega
  · rw [InterleavedWalkPartition.numSingleEdges_ofChain]; exact hm_le
  · exact InterleavedWalkPartition.allSubpaths_ofChain π
      ((weightedComputeSubpathsChain G w verts F π k).length - 1)
      (fun i ↦ (weightedComputeSubpathsChain G w verts F π k)[i]!)
      hL0 hL_last hstrict _
      (fun ha hb _ ↦ isWeightedFaultReplacementPath_copy (F.card / k) ha hb _)
      hmid_seg hlast_seg

/-- Explicit operation count of `weightedComputeSubpathsAux`. -/
noncomputable def weightedComputeSubpathsAuxSteps {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t)
    (budget : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, a =>
    let b := weightedBinarySearchEndpoint G w verts F π budget a a π.length
    let step := weightedBinarySearchEndpointSteps G w verts F π budget a a π.length
    if b < π.length then
      step + weightedComputeSubpathsAuxSteps G w verts F π budget fuel (b + 1)
    else
      step + 1

/-- Total explicit operation count of `weightedComputeSubpaths`. -/
noncomputable def weightedComputeSubpathsSteps {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (k : ℕ) : ℕ :=
  weightedComputeSubpathsAuxSteps G w verts F π (F.card / k) (π.length + 1) 0

/-- Polynomial worst-case operation upper bound for `weightedComputeSubpaths`. -/
def weightedComputeSubpathsOpBound (nV nF len : ℕ) : ℕ :=
  (len + 2) * ((Nat.log2 len + 2) * (faultReduceOpBound nV nF + 1) + 1)

private lemma weightedComputeSubpathsAuxSteps_le {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (budget : ℕ) :
    ∀ (fuel a : ℕ),
      weightedComputeSubpathsAuxSteps G w verts F π budget fuel a ≤
        (fuel + 1) * ((Nat.log2 π.length + 2) * (faultReduceOpBound verts.length F.card + 1) + 1)
  | 0, _ => by
    dsimp only [weightedComputeSubpathsAuxSteps]
    rw [Nat.zero_add, Nat.one_mul]
    omega
  | fuel + 1, a => by
    dsimp only [weightedComputeSubpathsAuxSteps]
    have hbs_le := weightedBinarySearchEndpointSteps_le G w verts F π budget a a π.length
    have hlog_le : Nat.log2 (π.length - a) ≤ Nat.log2 π.length :=
      wlog2_mono (Nat.sub_le _ _)
    have hbs_le' : weightedBinarySearchEndpointSteps G w verts F π budget a a π.length ≤
        (Nat.log2 π.length + 2) * (faultReduceOpBound verts.length F.card + 1) :=
      hbs_le.trans (Nat.mul_le_mul_right _ (by omega))
    set b := weightedBinarySearchEndpoint G w verts F π budget a a π.length
    split_ifs
    · have ih := weightedComputeSubpathsAuxSteps_le G w verts F π budget fuel (b + 1)
      rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
      omega
    · rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
      omega

/-- Worst-case polynomial operation bound on `weightedComputeSubpaths` (`poly(|V|, |F|, |π|)`). -/
theorem weightedComputeSubpathsSteps_le {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (verts : List V) (F : Finset (Sym2 V))
    [DecidablePred (· ∈ F)] {s t : V} (π : G.Walk s t) (k : ℕ) :
    weightedComputeSubpathsSteps G w verts F π k ≤
      weightedComputeSubpathsOpBound verts.length F.card π.length :=
  weightedComputeSubpathsAuxSteps_le G w verts F π (F.card / k) (π.length + 1) 0

end WeightedFaultReduceAndComputeSubpaths

section CombinedMainTheorem

/-- **Main Unweighted Tradeoff Theorem (`\label{thm:intromain}`, signed `ℤ` formulation)**:
For all positive integers `k` and `f : ℕ`, `(8k + 1, ⌊f / k⌋)` is restorable in every universe `u`,
while `(2k, ⌊f / k⌋ - 2)` is not restorable. -/
theorem main_result {f k : ℕ} (hk : 1 ≤ k) :
    IsRestorable.{u} f (8 * k + 1) ((f / k : ℕ) : ℤ) ∧
    ¬ IsRestorable.{u} f (2 * k) (((f / k : ℕ) : ℤ) - 2) :=
  ⟨isRestorable_eight_mul_add_one.{u} hk, isRestorable_two_mul_div_sub_two_false.{u} hk⟩

/-- **Main Unweighted Tradeoff Theorem (`\label{thm:intromain}`, `ℕ` formulation)**:
For all positive integers `k` with `2k ≤ f` (so `f / k - 2` does not truncate at `0` in `ℕ`),
`(8k + 1, f / k)` is restorable in `IsRestorableNat` while `(2k, f / k - 2)` is not restorable. -/
theorem main_result_nat {f k : ℕ} (hk : 1 ≤ k) (hfk : 2 * k ≤ f) :
    IsRestorableNat.{u} f (8 * k + 1) (f / k) ∧
    ¬ IsRestorableNat.{u} f (2 * k) (f / k - 2) :=
  ⟨isRestorableNat_eight_mul_add_one.{u} hk, isRestorableNat_two_mul_div_sub_two_false.{u} hk hfk⟩

end CombinedMainTheorem

end

end Papers.arxiv_2309_07964
