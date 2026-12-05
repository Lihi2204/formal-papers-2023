module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.ActivationPath
public import Papers.arxiv_2307_12646.ThreeCostAlgo
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# 1.5-approximation reduction for Activation 2-DP (Lemma 1)

Formalizes the endpoint-threshold guessing reduction (`arXiv:2307.12646` §1, Lemma 1, lines
184–199) showing that an exact polynomial-time algorithm for
*Activation 2-DP Augmentation* implies a polynomial-time `1.5`-approximation (`3/2`) algorithm for
*Activation 2-DP*. Also provides the reusable endpoint-zeroing subinstance construction
`zeroEndsPairs` / `zeroEndsInstance` shared with the Lemma 2 reduction.

## Main definitions

* `zeroEndsFilter`, `zeroEndsPairs`, `zeroEndsInstance`, `liftZeroEnds`: filtering edges by
  endpoint activation budgets `(l_u, l_v)` and zeroing endpoint activation costs at `u` and `v`.
* `approxTwoDPStep`, `approxTwoDPFromAug`: the `1.5`-approximation algorithm for *Activation 2-DP*
  parameterized by an exact *Activation 2-DP Augmentation* solver.

## Main results

* `admitsPolyTimeApproxTwoDP_of_aug`: **Lemma 1** — if
  *Activation 2-DP Augmentation* admits a polynomial-time algorithm, then *Activation 2-DP* admits
  a polynomial-time `1.5`-approximation algorithm.
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reusable endpoint-budget filtering and zeroing subinstance -/

/-- Filter a single `(e, idx)` pair to edges activated by `(l_u, l_v)` at `u, v`, zeroing endpoint
costs at `u` and `v`. -/
@[expose] def zeroEndsFilter (u v l_u l_v : ℕ) (ep : ActivationEdge × ℕ) :
    List (ActivationEdge × ℕ) :=
  let e := ep.1
  let idx := ep.2
  if decide (e.costAt u ≤ l_u) && decide (e.costAt v ≤ l_v) then
    let cu := if e.u == u || e.u == v then 0 else e.costU
    let cv := if e.v == u || e.v == v then 0 else e.costV
    [(⟨e.u, e.v, cu, cv⟩, idx)]
  else []

/-- List of endpoint-zeroed edges paired with their original edge indices in `I`. -/
@[expose] def zeroEndsPairs (I : ActivationInstance) (u v l_u l_v : ℕ) :
    List (ActivationEdge × ℕ) :=
  I.edges.zipIdx.flatMap fun ep => zeroEndsFilter u v l_u l_v ep

/-- Endpoint-zeroed subinstance `(V, E(l_u, l_v), c', u, v)` with costs at `u` and `v` zeroed. -/
abbrev zeroEndsInstance (I : ActivationInstance) (u v l_u l_v : ℕ) :
    ActivationInstance :=
  ⟨I.numVerts, (zeroEndsPairs I u v l_u l_v).map Prod.fst, u, v⟩

/-- Lift a list of subinstance edge indices back to normalized original edge indices in `I`. -/
@[expose] def liftZeroEnds (I : ActivationInstance) (pairs : List (ActivationEdge × ℕ))
    (L_sub : List ℕ) : List ℕ :=
  I.normalizeEdges ((L_sub.filter fun i => decide (i < pairs.length)).map fun i =>
    (pairs.getD i (defaultActEdge, 0)).2)

/-- Specification of any `(e', origIdx) ∈ zeroEndsPairs I u v l_u l_v`. -/
theorem mem_zeroEndsPairs_spec {I : ActivationInstance} {u v l_u l_v : ℕ}
    {e' : ActivationEdge} {origIdx : ℕ}
    (hmem : (e', origIdx) ∈ zeroEndsPairs I u v l_u l_v) :
    ∃ hlt : origIdx < I.edges.length,
      let e0 := I.edges[origIdx]'hlt
      e'.u = e0.u ∧ e'.v = e0.v ∧
      e0.costAt u ≤ l_u ∧ e0.costAt v ≤ l_v ∧
      e'.costU = (if e0.u = u ∨ e0.u = v then 0 else e0.costU) ∧
      e'.costV = (if e0.v = u ∨ e0.v = v then 0 else e0.costV) := by
  simp only [zeroEndsPairs, List.mem_flatMap] at hmem
  obtain ⟨ep, hep, hfilt⟩ := hmem
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hep
  rw [List.length_zipIdx] at hk
  rw [List.getElem_zipIdx] at hget
  have he1 : ep.1 = I.edges[k]'hk := (congrArg Prod.fst hget).symm
  have he2 : ep.2 = k := by simpa using (congrArg Prod.snd hget).symm
  have he1' : I.edges[ep.2]'(he2 ▸ hk) = ep.1 := by simpa [he2] using he1.symm
  unfold zeroEndsFilter at hfilt
  dsimp only at hfilt
  cases hbud : (decide (ep.1.costAt u ≤ l_u) && decide (ep.1.costAt v ≤ l_v)) with
  | true =>
    simp only [hbud, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hfilt
    rcases hfilt with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbud
    refine ⟨he2 ▸ hk, by simp [he1'], by simp [he1'], he1'.symm ▸ hbud.1,
      he1'.symm ▸ hbud.2, ?_, ?_⟩
    · rw [he1']
      by_cases h : ep.1.u = u ∨ ep.1.u = v
      · rcases h with h | h <;> simp [h]
      · push Not at h; simp [h.1, h.2]
    · rw [he1']
      by_cases h : ep.1.v = u ∨ ep.1.v = v
      · rcases h with h | h <;> simp [h]
      · push Not at h; simp [h.1, h.2]
  | false => simp [hbud] at hfilt

/-- Original indices stored in `zeroEndsPairs` are pairwise distinct (duplicate-free). -/
theorem nodup_map_snd_zeroEndsPairs (I : ActivationInstance) (u v l_u l_v : ℕ) :
    ((zeroEndsPairs I u v l_u l_v).map Prod.snd).Nodup := by
  have haux : ∀ (l : List (ActivationEdge × ℕ)),
      (l.map Prod.snd).Nodup →
      ((l.flatMap fun ep => zeroEndsFilter u v l_u l_v ep).map Prod.snd).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons ep rest ih =>
      intro hnod
      rw [List.map_cons, List.nodup_cons] at hnod
      rw [List.flatMap_cons, List.map_append]
      unfold zeroEndsFilter
      dsimp only
      cases hbud : (decide (ep.1.costAt u ≤ l_u) && decide (ep.1.costAt v ≤ l_v)) with
      | true =>
        simp only [↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnod.2⟩
        rw [List.mem_map] at hmem
        obtain ⟨p, hp, hp2⟩ := hmem
        rw [List.mem_flatMap] at hp
        obtain ⟨ep', hep', hfilt'⟩ := hp
        cases hb' : (decide (ep'.1.costAt u ≤ l_u) && decide (ep'.1.costAt v ≤ l_v)) with
        | true =>
          simp only [hb', ↓reduceIte, List.mem_singleton] at hfilt'
          subst hfilt'
          exact hnod.1 (List.mem_map.2 ⟨ep', hep', hp2⟩)
        | false => simp [hb'] at hfilt'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append]
        exact ih hnod.2
  apply haux
  have hmap : (I.edges.zipIdx.map Prod.snd) = List.range I.edges.length := by
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp [List.getElem_range]
  rw [hmap]
  exact List.nodup_range

/-- Validity of `zeroEndsInstance I u v l_u l_v` whenever `I.Valid`, `u, v < I.numVerts`,
`u ≠ v`. -/
theorem zeroEndsInstance_valid {I : ActivationInstance} (hI : I.Valid) {u v l_u l_v : ℕ}
    (hu : u < I.numVerts) (hv : v < I.numVerts) (huv : u ≠ v) :
    (zeroEndsInstance I u v l_u l_v).Valid where
  s_lt := hu
  t_lt := hv
  s_ne_t := huv
  edges_valid := by
    intro e' he'
    obtain ⟨⟨e'', origIdx⟩, hmem, rfl⟩ := List.mem_map.1 he'
    obtain ⟨hlt, heu, hev, -⟩ := mem_zeroEndsPairs_spec hmem
    have horig := hI.edges_valid (I.edges[origIdx]'hlt) (List.getElem_mem hlt)
    exact ⟨heu ▸ horig.1, hev ▸ horig.2.1, by rw [heu, hev]; exact horig.2.2⟩

/-- Every edge in `zeroEndsInstance I u v l_u l_v` has zero activation cost at `u` and `v`. -/
theorem zeroEndsInstance_costAt_ends {I : ActivationInstance} {u v l_u l_v : ℕ}
    (k : Fin (zeroEndsInstance I u v l_u l_v).edges.length) :
    ((zeroEndsInstance I u v l_u l_v).edges[k]).costAt u = 0 ∧
    ((zeroEndsInstance I u v l_u l_v).edges[k]).costAt v = 0 := by
  have hk_lt : k.val < (zeroEndsPairs I u v l_u l_v).length := by
    simpa [zeroEndsInstance] using k.isLt
  have hk_eq : (zeroEndsInstance I u v l_u l_v).edges[k] =
      ((zeroEndsPairs I u v l_u l_v)[k.val]'hk_lt).1 := by
    change ((zeroEndsPairs I u v l_u l_v).map Prod.fst)[k.val]'k.isLt = _
    rw [List.getElem_map]
  obtain ⟨hlt, heu, hev, _, _, hcU, hcV⟩ := mem_zeroEndsPairs_spec (List.getElem_mem hk_lt)
  rw [hk_eq]
  set e1 := ((zeroEndsPairs I u v l_u l_v)[k.val]'hk_lt).1
  set e0 := I.edges[((zeroEndsPairs I u v l_u l_v)[k.val]'hk_lt).2]'hlt
  have heu' : e1.u = e0.u := heu
  have hev' : e1.v = e0.v := hev
  have hcU' : e1.costU = if e0.u = u ∨ e0.u = v then 0 else e0.costU := hcU
  have hcV' : e1.costV = if e0.v = u ∨ e0.v = v then 0 else e0.costV := hcV
  constructor
  · by_cases h1 : u = e1.u
    · rw [e1.costAt_of_eq_u h1, hcU']; simp [← heu', ← h1]
    · by_cases h2 : u = e1.v
      · rw [e1.costAt_of_ne_u_eq_v h1 h2, hcV']; simp [← hev', ← h2]
      · exact e1.costAt_of_ne h1 h2
  · by_cases h1 : v = e1.u
    · rw [e1.costAt_of_eq_u h1, hcU']; simp [← heu', ← h1]
    · by_cases h2 : v = e1.v
      · rw [e1.costAt_of_ne_u_eq_v h1 h2, hcV']; simp [← hev', ← h2]
      · exact e1.costAt_of_ne h1 h2

/-- Lifting any subinstance edge set `F_sub` via `zeroEndsPairs`: preserves 2-DP connectivity
and bounds original activation cost at `u`, `v`, and `V \ {u, v}`. -/
theorem liftZeroEnds_spec {I : ActivationInstance} {u v l_u l_v : ℕ}
    (hu : u < I.numVerts) (hv : v < I.numVerts) (L_sub : List ℕ) :
    let pairs := zeroEndsPairs I u v l_u l_v
    let I' := zeroEndsInstance I u v l_u l_v
    let F_sub := I'.edgeFinset L_sub
    let F_orig := I.edgeFinset (liftZeroEnds I pairs L_sub)
    (HasTwoInternallyDisjointPaths (I'.toGraph (F_sub : Set (Fin I'.edges.length)))
      ⟨u, hu⟩ ⟨v, hv⟩ →
      HasTwoInternallyDisjointPaths (I.toGraph (F_orig : Set (Fin I.edges.length)))
        ⟨u, hu⟩ ⟨v, hv⟩) ∧
    I.levelAt F_orig ⟨u, hu⟩ ≤ l_u ∧
    I.levelAt F_orig ⟨v, hv⟩ ≤ l_v ∧
    (∀ w : Fin I.numVerts, w.val ≠ u → w.val ≠ v → I.levelAt F_orig w ≤ I'.levelAt F_sub w) := by
  intro pairs I' F_sub F_orig
  have hF_mem : ∀ j : Fin I.edges.length, j ∈ F_orig ↔
      ∃ k : Fin I'.edges.length, k ∈ F_sub ∧
        (pairs[k.val]'(by simpa [I', zeroEndsInstance] using k.isLt)).2 = j.val := by
    intro j
    simp only [F_orig, liftZeroEnds, ActivationInstance.edgeFinset_normalizeEdges,
      ActivationInstance.mem_edgeFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨hkL, hk_lt⟩, hget⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt] at hget
      exact ⟨⟨k, by simpa [I', zeroEndsInstance] using hk_lt⟩, I'.mem_edgeFinset.2 hkL, hget⟩
    · rintro ⟨k, hk_sub, hk_eq⟩
      have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
      refine ⟨k.val, ⟨I'.mem_edgeFinset.1 hk_sub, hk_lt⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
      exact hk_eq
  -- Injective map `edgeMap : Fin I'.edges.length → Fin I.edges.length`
  have hlt_orig : ∀ k : Fin I'.edges.length,
      (pairs[k.val]'(by simpa [I', zeroEndsInstance] using k.isLt)).2 < I.edges.length := by
    intro k
    have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
    exact (mem_zeroEndsPairs_spec (List.getElem_mem hk_lt)).1
  let edgeMap (k : Fin I'.edges.length) : Fin I.edges.length :=
    ⟨(pairs[k.val]'(by simpa [I', zeroEndsInstance] using k.isLt)).2, hlt_orig k⟩
  have hedgeMap_inj : Function.Injective edgeMap := by
    intro k1 k2 heq
    have hnod := nodup_map_snd_zeroEndsPairs I u v l_u l_v
    have hk1 : k1.val < (pairs.map Prod.snd).length := by
      simpa [I', zeroEndsInstance] using k1.isLt
    have hk2 : k2.val < (pairs.map Prod.snd).length := by
      simpa [I', zeroEndsInstance] using k2.isLt
    have hget : (pairs.map Prod.snd)[k1.val]'hk1 = (pairs.map Prod.snd)[k2.val]'hk2 := by
      simpa [List.getElem_map] using congrArg Fin.val heq
    have hfin : (⟨k1.val, hk1⟩ : Fin (pairs.map Prod.snd).length) = ⟨k2.val, hk2⟩ :=
      (List.nodup_iff_injective_getElem.1 hnod) hget
    exact Fin.ext (congrArg (Fin.val (n := (pairs.map Prod.snd).length)) hfin)
  -- Map walks from `I'.toGraph F_sub` to `I.toGraph F_orig` preserving support and mapping edges
  have hmap_walk : ∀ {x y : Fin I.numVerts}
      (p : (I'.toGraph (F_sub : Set (Fin I'.edges.length))).Walk x y),
      ∃ q : (I.toGraph (F_orig : Set (Fin I.edges.length))).Walk x y,
        q.support = p.support ∧ q.edges = p.edges.map edgeMap := by
    intro x y p
    induction p with
    | nil => exact ⟨Graph.Walk.nil, by simp, by simp⟩
    | @cons x z y k hk rest ih =>
      rw [I'.toGraph_isLink_iff] at hk
      obtain ⟨hk_sub, hk_ends⟩ := hk
      have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
      have hk_eq : I'.edges[k] = (pairs[k.val]'hk_lt).1 := by
        change (pairs.map Prod.fst)[k.val]'k.isLt = _
        rw [List.getElem_map]
      obtain ⟨_, heu, hev, -⟩ := mem_zeroEndsPairs_spec (List.getElem_mem hk_lt)
      simp only [List.get_eq_getElem] at heu hev
      have hj_link : (I.toGraph (F_orig : Set (Fin I.edges.length))).IsLink (edgeMap k) x z := by
        rw [I.toGraph_isLink_iff]
        refine ⟨Finset.mem_coe.2 ((hF_mem (edgeMap k)).2 ⟨k, hk_sub, rfl⟩), ?_⟩
        rw [hk_eq, heu, hev] at hk_ends
        exact hk_ends
      obtain ⟨qrest, hsup, hed⟩ := ih
      exact ⟨Graph.Walk.cons (edgeMap k) hj_link qrest,
        by simp [Graph.Walk.support_cons, hsup],
        by simp [Graph.Walk.edges_cons, hed]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h2dp
    obtain ⟨p1, p2, hp1, hp2, hed, hid⟩ := hasTwoInternallyDisjointPaths_iff.1 h2dp
    obtain ⟨q1, hsup1, hed1⟩ := hmap_walk p1
    obtain ⟨q2, hsup2, hed2⟩ := hmap_walk p2
    rw [hasTwoInternallyDisjointPaths_iff]
    refine ⟨q1, q2,
      (Graph.Walk.isPath_def _).2 (hsup1 ▸ (Graph.Walk.isPath_def _).1 hp1),
      (Graph.Walk.isPath_def _).2 (hsup2 ▸ (Graph.Walk.isPath_def _).1 hp2), ?_, ?_⟩
    · intro j hj1 hj2
      rw [hed1, List.mem_map] at hj1
      rw [hed2, List.mem_map] at hj2
      obtain ⟨k1, hk1, rfl⟩ := hj1
      obtain ⟨k2, hk2, heq⟩ := hj2
      exact hed hk1 ((hedgeMap_inj heq) ▸ hk2)
    · rw [Graph.Walk.internallyDisjoint_def] at hid ⊢
      intro w hw1 hw2
      exact hid w (hsup1 ▸ hw1) (hsup2 ▸ hw2)
  · rw [I.levelAt_le_iff]
    intro j hj
    obtain ⟨k, -, hk_eq⟩ := (hF_mem j).1 hj
    have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
    have hpair_mem : ((pairs[k.val]'hk_lt).1, j.val) ∈ pairs := by
      have : ((pairs[k.val]'hk_lt).1, j.val) = pairs[k.val]'hk_lt := Prod.ext rfl hk_eq.symm
      rw [this]; exact List.getElem_mem hk_lt
    exact (mem_zeroEndsPairs_spec hpair_mem).2.2.2.1
  · rw [I.levelAt_le_iff]
    intro j hj
    obtain ⟨k, -, hk_eq⟩ := (hF_mem j).1 hj
    have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
    have hpair_mem : ((pairs[k.val]'hk_lt).1, j.val) ∈ pairs := by
      have : ((pairs[k.val]'hk_lt).1, j.val) = pairs[k.val]'hk_lt := Prod.ext rfl hk_eq.symm
      rw [this]; exact List.getElem_mem hk_lt
    exact (mem_zeroEndsPairs_spec hpair_mem).2.2.2.2.1
  · intro w hwu hwv
    rw [I.levelAt_le_iff]
    intro j hj
    obtain ⟨k, hk_sub, hk_eq⟩ := (hF_mem j).1 hj
    have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
    have hpair_mem : ((pairs[k.val]'hk_lt).1, j.val) ∈ pairs := by
      have : ((pairs[k.val]'hk_lt).1, j.val) = pairs[k.val]'hk_lt := Prod.ext rfl hk_eq.symm
      rw [this]; exact List.getElem_mem hk_lt
    obtain ⟨_, heu, hev, _, _, hcU, hcV⟩ := mem_zeroEndsPairs_spec hpair_mem
    have hk_edge : I'.edges[k] = (pairs[k.val]'hk_lt).1 := by
      change (pairs.map Prod.fst)[k.val]'k.isLt = _
      rw [List.getElem_map]
    have hcost_eq : (I.edges[j]).costAt w.val = (I'.edges[k]).costAt w.val := by
      rw [hk_edge]
      set e0 : ActivationEdge := I.edges[j]
      set e1 : ActivationEdge := (pairs[k.val]'hk_lt).1
      have heu' : e1.u = e0.u := heu
      have hev' : e1.v = e0.v := hev
      have hcU' : e1.costU = if e0.u = u ∨ e0.u = v then 0 else e0.costU := hcU
      have hcV' : e1.costV = if e0.v = u ∨ e0.v = v then 0 else e0.costV := hcV
      change e0.costAt w.val = e1.costAt w.val
      by_cases h1 : w.val = e0.u
      · rw [e0.costAt_of_eq_u h1, e1.costAt_of_eq_u (h1.trans heu'.symm), hcU']
        have hne : ¬ (e0.u = u ∨ e0.u = v) := by
          rintro (h | h) <;> [exact hwu (h1.trans h); exact hwv (h1.trans h)]
        simp only [hne, ↓reduceIte]
      · by_cases h2 : w.val = e0.v
        · rw [e0.costAt_of_ne_u_eq_v h1 h2,
            e1.costAt_of_ne_u_eq_v (heu' ▸ h1) (h2.trans hev'.symm), hcV']
          have hne : ¬ (e0.v = u ∨ e0.v = v) := by
            rintro (h | h) <;> [exact hwu (h2.trans h); exact hwv (h2.trans h)]
          simp only [hne, ↓reduceIte]
        · rw [e0.costAt_of_ne h1 h2, e1.costAt_of_ne (heu' ▸ h1) (hev' ▸ h2)]
    rw [hcost_eq]
    exact I'.costAt_le_levelAt hk_sub w

/-- Projecting any edge set `F` of `I` under upper bounds `I.levelAt F u ≤ l_u`,
`I.levelAt F v ≤ l_v` into `zeroEndsInstance I u v l_u l_v`: preserves 2-DP connectivity and
removes `I.levelAt F u + I.levelAt F v` from `actCost`. -/
theorem project_to_zeroEndsInstance {I : ActivationInstance} {u v l_u l_v : ℕ}
    (hu : u < I.numVerts) (hv : v < I.numVerts) (huv : u ≠ v)
    (F : Finset (Fin I.edges.length))
    (hl_u : I.levelAt F ⟨u, hu⟩ ≤ l_u) (hl_v : I.levelAt F ⟨v, hv⟩ ≤ l_v) :
    let I' := zeroEndsInstance I u v l_u l_v
    ∃ F_sub : Finset (Fin I'.edges.length),
      (HasTwoInternallyDisjointPaths (I.toGraph (F : Set (Fin I.edges.length))) ⟨u, hu⟩ ⟨v, hv⟩ →
        HasTwoInternallyDisjointPaths (I'.toGraph (F_sub : Set (Fin I'.edges.length)))
          ⟨u, hu⟩ ⟨v, hv⟩) ∧
      (∀ w : Fin I.numVerts, I'.levelAt F_sub w ≤
        if w.val = u ∨ w.val = v then 0 else I.levelAt F w) ∧
      I'.actCost F_sub + I.levelAt F ⟨u, hu⟩ + I.levelAt F ⟨v, hv⟩ ≤ I.actCost F := by
  intro I'
  set pairs := zeroEndsPairs I u v l_u l_v
  -- Every `j ∈ F` has a corresponding `k : Fin I'.edges.length` in `pairs`
  have hex_k : ∀ j ∈ F, ∃ k : Fin I'.edges.length,
      (pairs[k.val]'(by simpa [I', zeroEndsInstance] using k.isLt)).2 = j.val := by
    intro j hj
    have hbu : (I.edges[j]).costAt u ≤ l_u := (I.costAt_le_levelAt hj ⟨u, hu⟩).trans hl_u
    have hbv : (I.edges[j]).costAt v ≤ l_v := (I.costAt_le_levelAt hj ⟨v, hv⟩).trans hl_v
    have hmem : (⟨I.edges[j].u, I.edges[j].v,
        if I.edges[j].u == u || I.edges[j].u == v then 0 else I.edges[j].costU,
        if I.edges[j].v == u || I.edges[j].v == v then 0 else I.edges[j].costV⟩, j.val) ∈
        pairs := by
      simp only [pairs, zeroEndsPairs, List.mem_flatMap]
      refine ⟨(I.edges[j], j.val), ?_, ?_⟩
      · have hlt : j.val < I.edges.zipIdx.length := by rw [List.length_zipIdx]; exact j.isLt
        have hget : I.edges.zipIdx[j.val]'hlt = (I.edges[j], j.val) := by
          simp [List.getElem_zipIdx]
        exact hget ▸ List.getElem_mem hlt
      · unfold zeroEndsFilter
        dsimp only
        have hbud : (decide (I.edges[j].costAt u ≤ l_u) &&
            decide (I.edges[j].costAt v ≤ l_v)) = true :=
          Bool.and_eq_true_iff.2 ⟨decide_eq_true hbu, decide_eq_true hbv⟩
        simp only [hbud, ↓reduceIte, List.mem_singleton]
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, by simpa [I', zeroEndsInstance] using hidx⟩, congrArg Prod.snd hget⟩
  let F_sub : Finset (Fin I'.edges.length) :=
    Finset.univ.filter fun k : Fin I'.edges.length =>
      ∃ j ∈ F, (pairs[k.val]'(by simpa [I', zeroEndsInstance] using k.isLt)).2 = j.val
  have hmap_walk : ∀ {x y : Fin I.numVerts}
      (p : (I.toGraph (F : Set (Fin I.edges.length))).Walk x y),
      ∃ q : (I'.toGraph (F_sub : Set (Fin I'.edges.length))).Walk x y,
        q.support = p.support ∧
        ∀ k ∈ q.edges,
          (pairs[k.val]'(by simpa [I', zeroEndsInstance] using k.isLt)).2 ∈
            p.edges.map Fin.val := by
    intro x y p
    induction p with
    | nil => exact ⟨Graph.Walk.nil, by simp, fun _ h => by simp at h⟩
    | @cons x z y j hj rest ih =>
      rw [I.toGraph_isLink_iff] at hj
      obtain ⟨hjF, hj_ends⟩ := hj
      obtain ⟨k, hk_eq⟩ := hex_k j (Finset.mem_coe.1 hjF)
      have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
      have hk_edge : I'.edges[k] = (pairs[k.val]'hk_lt).1 := by
        change (pairs.map Prod.fst)[k.val]'k.isLt = _
        rw [List.getElem_map]
      have hpair_mem : ((pairs[k.val]'hk_lt).1, j.val) ∈ pairs := by
        have : ((pairs[k.val]'hk_lt).1, j.val) = pairs[k.val]'hk_lt := Prod.ext rfl hk_eq.symm
        rw [this]; exact List.getElem_mem hk_lt
      obtain ⟨_, heu, hev, -⟩ := mem_zeroEndsPairs_spec hpair_mem
      have hk_link : (I'.toGraph (F_sub : Set (Fin I'.edges.length))).IsLink k x z := by
        rw [I'.toGraph_isLink_iff]
        refine ⟨Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hjF, hk_eq⟩), ?_⟩
        rw [hk_edge, heu, hev]
        exact hj_ends
      obtain ⟨qrest, hsup, hed⟩ := ih
      refine ⟨Graph.Walk.cons k hk_link qrest, by simp [Graph.Walk.support_cons, hsup], ?_⟩
      intro k' hk'
      rw [Graph.Walk.edges_cons, List.mem_cons] at hk'
      rw [Graph.Walk.edges_cons, List.map_cons, List.mem_cons]
      rcases hk' with rfl | hkr
      · exact Or.inl hk_eq
      · exact Or.inr (hed k' hkr)
  have hlev : ∀ w : Fin I.numVerts, I'.levelAt F_sub w ≤
      if w.val = u ∨ w.val = v then 0 else I.levelAt F w := by
    intro w
    rw [I'.levelAt_le_iff]
    intro k hk_sub
    obtain ⟨j, hjF, hk_eq⟩ := (Finset.mem_filter.1 hk_sub).2
    have hk_lt : k.val < pairs.length := by simpa [I', zeroEndsInstance] using k.isLt
    have hk_edge : I'.edges[k] = (pairs[k.val]'hk_lt).1 := by
      change (pairs.map Prod.fst)[k.val]'k.isLt = _
      rw [List.getElem_map]
    by_cases hwuv : w.val = u ∨ w.val = v
    · simp only [hwuv, ↓reduceIte]
      rcases hwuv with hwu | hwv
      · rw [hwu, (zeroEndsInstance_costAt_ends k).1]
      · rw [hwv, (zeroEndsInstance_costAt_ends k).2]
    · simp only [hwuv, ↓reduceIte]
      push Not at hwuv
      have hpair_mem : ((pairs[k.val]'hk_lt).1, j.val) ∈ pairs := by
        have : ((pairs[k.val]'hk_lt).1, j.val) = pairs[k.val]'hk_lt := Prod.ext rfl hk_eq.symm
        rw [this]; exact List.getElem_mem hk_lt
      obtain ⟨_, heu, hev, _, _, hcU, hcV⟩ := mem_zeroEndsPairs_spec hpair_mem
      have hcost_le : (I'.edges[k]).costAt w.val ≤ (I.edges[j]).costAt w.val := by
        rw [hk_edge]
        set e0 : ActivationEdge := I.edges[j]
        set e1 : ActivationEdge := (pairs[k.val]'hk_lt).1
        have heu' : e1.u = e0.u := heu
        have hev' : e1.v = e0.v := hev
        have hcU' : e1.costU = if e0.u = u ∨ e0.u = v then 0 else e0.costU := hcU
        have hcV' : e1.costV = if e0.v = u ∨ e0.v = v then 0 else e0.costV := hcV
        change e1.costAt w.val ≤ e0.costAt w.val
        by_cases h1 : w.val = e0.u
        · rw [e1.costAt_of_eq_u (h1.trans heu'.symm), e0.costAt_of_eq_u h1, hcU']
          split_ifs
          · exact Nat.zero_le _
          · exact le_rfl
        · by_cases h2 : w.val = e0.v
          · rw [e1.costAt_of_ne_u_eq_v (heu' ▸ h1) (h2.trans hev'.symm),
              e0.costAt_of_ne_u_eq_v h1 h2, hcV']
            split_ifs
            · exact Nat.zero_le _
            · exact le_rfl
          · rw [e1.costAt_of_ne (heu' ▸ h1) (hev' ▸ h2), e0.costAt_of_ne h1 h2]
      exact hcost_le.trans (I.costAt_le_levelAt hjF w)
  refine ⟨F_sub, ?_, hlev, ?_⟩
  · intro h2dp
    obtain ⟨p1, p2, hp1, hp2, hed, hid⟩ := hasTwoInternallyDisjointPaths_iff.1 h2dp
    obtain ⟨q1, hsup1, hed1⟩ := hmap_walk p1
    obtain ⟨q2, hsup2, hed2⟩ := hmap_walk p2
    rw [hasTwoInternallyDisjointPaths_iff]
    refine ⟨q1, q2,
      (Graph.Walk.isPath_def _).2 (hsup1 ▸ (Graph.Walk.isPath_def _).1 hp1),
      (Graph.Walk.isPath_def _).2 (hsup2 ▸ (Graph.Walk.isPath_def _).1 hp2), ?_, ?_⟩
    · intro k hk1 hk2
      obtain ⟨j1, hj1, hjk1⟩ := List.mem_map.1 (hed1 k hk1)
      obtain ⟨j2, hj2, hjk2⟩ := List.mem_map.1 (hed2 k hk2)
      exact hed hj1 ((Fin.ext (hjk1.trans hjk2.symm)) ▸ hj2)
    · rw [Graph.Walk.internallyDisjoint_def] at hid ⊢
      intro w hw1 hw2
      exact hid w (hsup1 ▸ hw1) (hsup2 ▸ hw2)
  · rw [I'.actCost_eq_sum, I.actCost_eq_sum]
    have hsplit : ∑ w : Fin I.numVerts, I.levelAt F w =
        I.levelAt F ⟨u, hu⟩ + I.levelAt F ⟨v, hv⟩ +
          ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => ¬ (w.val = u ∨ w.val = v)),
            I.levelAt F w := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun w : Fin I.numVerts => w.val = u ∨ w.val = v) (fun w => I.levelAt F w)).symm
      have hpair_set : Finset.univ.filter (fun w : Fin I.numVerts => w.val = u ∨ w.val = v) =
          {⟨u, hu⟩, ⟨v, hv⟩} := by
        ext w; simp [Fin.ext_iff]
      rw [hpair_set, Finset.sum_pair (fun h => huv (congrArg Fin.val h))] at h1
      exact h1
    have hsum_le : ∑ w : Fin I.numVerts, I'.levelAt F_sub w ≤
        ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => ¬ (w.val = u ∨ w.val = v)),
          I.levelAt F w := by
      calc ∑ w : Fin I.numVerts, I'.levelAt F_sub w
          ≤ ∑ w : Fin I.numVerts, if w.val = u ∨ w.val = v then 0 else I.levelAt F w :=
            Finset.sum_le_sum fun w _ => hlev w
        _ = ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => ¬ (w.val = u ∨ w.val = v)),
              I.levelAt F w := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases h : w.val = u ∨ w.val = v <;> simp [h]
    rw [hsplit]
    have hsum_le' : ∑ v : Fin I'.numVerts, I'.levelAt F_sub v ≤
        ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => ¬ (w.val = u ∨ w.val = v)),
          I.levelAt F w := hsum_le
    omega

/-! ### Lemma 1 algorithm and 1.5-approximation proof -/

/-- Single threshold-guess step `(l_s, l_t)` of Lemma 1: zero activation costs
at `s, t` under budgets `(l_s, l_t)`, solve *Activation `st`-Path* to obtain `P`, augment `P`
optimally via `augSolve`, and evaluate the lifted solution's activation cost. -/
@[expose] def approxTwoDPStep (augSolve : AugInstance → Option (List ℕ))
    (I : ActivationInstance) (l_s l_t : ℕ) : Option (ℕ × List ℕ) :=
  let pairs := zeroEndsPairs I I.s I.t l_s l_t
  let I' : ActivationInstance := ⟨I.numVerts, pairs.map Prod.fst, I.s, I.t⟩
  (solveActivationPath I').elim none fun P_sub =>
    let P_norm := I'.normalizeEdges P_sub
    (augSolve ⟨I', P_norm⟩).map fun F_sub =>
      let origL := liftZeroEnds I pairs (P_norm ++ F_sub)
      (I.actCostList origL, origL)

/-- 1.5-approximation algorithm for *Activation 2-DP* parameterized by an exact
*Activation 2-DP Augmentation* solver (Lemma 1). -/
@[expose] def approxTwoDPFromAug (augSolve : AugInstance → Option (List ℕ))
    (I : ActivationInstance) : Option (List ℕ) :=
  let cands :=
    (levelsAt I I.s).flatMap fun l_s =>
      (levelsAt I I.t).map fun l_t =>
        approxTwoDPStep augSolve I l_s l_t
  (cands.foldl betterBF none).map Prod.snd

private theorem foldl_betterBF_spec (cands : List (Option (ℕ × List ℕ))) :
    ∀ acc : Option (ℕ × List ℕ),
      (∀ z, cands.foldl betterBF acc = some z →
        acc = some z ∨ some z ∈ cands) ∧
      (∀ c L, (acc = some (c, L) ∨ some (c, L) ∈ cands) →
        ∃ z, cands.foldl betterBF acc = some z ∧ z.1 ≤ c) := by
  induction cands with
  | nil =>
    intro acc
    exact ⟨fun z hz => Or.inl hz, fun c L h => by
      rcases h with h | h
      · exact ⟨(c, L), h, le_rfl⟩
      · simp at h⟩
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons]
    have hrest := ih (betterBF acc x)
    constructor
    · intro z hz
      rcases hrest.1 z hz with h1 | h2
      · rcases betterBF_eq_some_iff h1 with ha | hx
        · exact Or.inl ha
        · exact Or.inr (Or.inl hx.symm)
      · exact Or.inr (Or.inr h2)
    · intro c L h
      rcases h with ha | rfl | hr
      · cases x with
        | none =>
          have hbf : betterBF acc none = some (c, L) := by simp [ha]
          exact hrest.2 c L (Or.inl hbf)
        | some p =>
          by_cases hle : p.1 < c
          · have hbf : betterBF acc (some p) = some p := by
              rw [ha, betterBF_some_some]; simp [hle]
            obtain ⟨z, hz, hzp⟩ := hrest.2 p.1 p.2 (Or.inl hbf)
            exact ⟨z, hz, hzp.trans hle.le⟩
          · have hbf : betterBF acc (some p) = some (c, L) := by
              rw [ha, betterBF_some_some]; simp [hle]
            exact hrest.2 c L (Or.inl hbf)
      · cases acc with
        | none =>
          have hbf : betterBF none (some (c, L)) = some (c, L) := rfl
          exact hrest.2 c L (Or.inl hbf)
        | some a =>
          by_cases hle : c < a.1
          · have hbf : betterBF (some a) (some (c, L)) = some (c, L) := by
              rw [betterBF_some_some]; simp [hle]
            exact hrest.2 c L (Or.inl hbf)
          · have hbf : betterBF (some a) (some (c, L)) = some a := by
              rw [betterBF_some_some]; simp [hle]
            obtain ⟨z, hz, hza⟩ := hrest.2 a.1 a.2 (Or.inl hbf)
            exact ⟨z, hz, hza.trans (by omega)⟩
      · exact hrest.2 c L (Or.inr hr)

/-- Exactness/feasibility and 3/2-approximation guarantee of `approxTwoDPFromAug` (Lemma 1). -/
theorem approxTwoDPFromAug_spec
    {augSolve : AugInstance → Option (List ℕ)}
    (haug : ∀ (A : AugInstance) (hA : A.Valid),
      (∀ L, augSolve A = some L →
        A.IsFeasible hA (A.graph.edgeFinset L) ∧
        ∀ F : Finset (Fin A.graph.edges.length), A.IsFeasible hA F →
          A.graph.actCost (A.graph.edgeFinset L) ≤ A.graph.actCost F) ∧
      (augSolve A = none → ∀ F : Finset (Fin A.graph.edges.length), ¬ A.IsFeasible hA F))
    {I : ActivationInstance} (hI : I.Valid) :
    (∀ L, approxTwoDPFromAug augSolve I = some L →
      I.IsFeasibleTwoDP hI (I.edgeFinset L) ∧
      ∀ F : Finset (Fin I.edges.length), I.IsFeasibleTwoDP hI F →
        2 * I.actCost (I.edgeFinset L) ≤ 3 * I.actCost F) ∧
    (approxTwoDPFromAug augSolve I = none →
      ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasibleTwoDP hI F) := by
  set cands :=
    (levelsAt I I.s).flatMap fun l_s =>
      (levelsAt I I.t).map fun l_t =>
        approxTwoDPStep augSolve I l_s l_t
  -- Every `some (c, origL) ∈ cands` is feasible for `I` with `c = I.actCost (I.edgeFinset origL)`
  have hcand_feas : ∀ c origL, some (c, origL) ∈ cands →
      I.IsFeasibleTwoDP hI (I.edgeFinset origL) ∧ c = I.actCost (I.edgeFinset origL) := by
    intro c origL hmem
    simp only [cands, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨l_s, _, l_t, _, hstep⟩ := hmem
    unfold approxTwoDPStep at hstep
    dsimp only at hstep
    set pairs := zeroEndsPairs I I.s I.t l_s l_t
    set I' := zeroEndsInstance I I.s I.t l_s l_t
    have hI'_valid : I'.Valid := zeroEndsInstance_valid hI hI.s_lt hI.t_lt hI.s_ne_t
    cases hP : solveActivationPath I' with
    | none => simp [pairs, I', hP] at hstep
    | some P_sub =>
      simp only [pairs, I', hP, Option.elim_some] at hstep
      set P_norm := I'.normalizeEdges P_sub
      change (augSolve ⟨I', P_norm⟩).map _ = some (c, origL) at hstep
      cases hF : augSolve ⟨I', P_norm⟩ with
      | none => rw [hF] at hstep; simp at hstep
      | some F_sub =>
        rw [hF] at hstep
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨hreachP, -⟩ := (solveActivationPath_spec hI'_valid).1 P_sub hP
        have hzero_eq : (⟨I', P_norm⟩ : AugInstance).zeroSet = I'.edgeFinset P_sub := by
          ext k
          rw [AugInstance.mem_zeroSet]
          change k.val ∈ I'.normalizeEdges P_sub ↔ k ∈ I'.edgeFinset P_sub
          rw [← I'.mem_edgeFinset, I'.edgeFinset_normalizeEdges]
        have hA'_valid : (⟨I', P_norm⟩ : AugInstance).Valid :=
          ⟨hI'_valid, fun _ hi => I'.lt_of_mem_normalizeEdges hi,
            hzero_eq.symm ▸ hreachP⟩
        obtain ⟨hA_feas, -⟩ := (haug ⟨I', P_norm⟩ hA'_valid).1 F_sub hF
        obtain ⟨-, h2dp'⟩ := (AugInstance.isFeasible_iff ⟨I', P_norm⟩ hA'_valid _).1 hA_feas
        have hunion_eq : (⟨I', P_norm⟩ : AugInstance).zeroSet ∪ I'.edgeFinset F_sub =
            I'.edgeFinset (P_norm ++ F_sub) := by
          ext k
          rw [Finset.mem_union, AugInstance.mem_zeroSet, ActivationInstance.mem_edgeFinset,
            ActivationInstance.mem_edgeFinset, List.mem_append]
        rw [hunion_eq] at h2dp'
        have hlift := (liftZeroEnds_spec (l_u := l_s) (l_v := l_t)
          hI.s_lt hI.t_lt (P_norm ++ F_sub)).1
        exact ⟨(I.isFeasibleTwoDP_iff hI _).2 (hlift h2dp'), I.actCostList_eq_actCost _⟩
  -- For any feasible `F*` of `I`, the guess `(l_s, l_t) = (ℓ_{F*}(s), ℓ_{F*}(t))` yields a
  -- candidate `some (c, origL) ∈ cands` with `2 * c ≤ 3 * I.actCost F*`.
  have hcand_approx : ∀ Fstar : Finset (Fin I.edges.length), I.IsFeasibleTwoDP hI Fstar →
      ∃ c origL, some (c, origL) ∈ cands ∧ 2 * c ≤ 3 * I.actCost Fstar := by
    intro Fstar hFstar
    set l_s := I.levelAt Fstar (I.srcFin hI)
    set l_t := I.levelAt Fstar (I.dstFin hI)
    set pairs := zeroEndsPairs I I.s I.t l_s l_t
    set I' := zeroEndsInstance I I.s I.t l_s l_t
    have hI'_valid : I'.Valid := zeroEndsInstance_valid hI hI.s_lt hI.t_lt hI.s_ne_t
    obtain ⟨Fstar_sub, hproj_2dp, -, hproj_cost⟩ :=
      project_to_zeroEndsInstance (l_u := l_s) (l_v := l_t) hI.s_lt hI.t_lt hI.s_ne_t Fstar
        le_rfl le_rfl
    have h2dp_sub : HasTwoInternallyDisjointPaths
        (I'.toGraph (Fstar_sub : Set (Fin I'.edges.length)))
        (I'.srcFin hI'_valid) (I'.dstFin hI'_valid) :=
      hproj_2dp ((I.isFeasibleTwoDP_iff hI Fstar).1 hFstar)
    obtain ⟨p1, p2, _, _, _, hid⟩ := hasTwoInternallyDisjointPaths_iff.1 h2dp_sub
    let E1 : Finset (Fin I'.edges.length) := Finset.univ.filter (· ∈ p1.edges)
    let E2 : Finset (Fin I'.edges.length) := Finset.univ.filter (· ∈ p2.edges)
    have hwalk_sub : ∀ {x y : Fin I.numVerts}
        (p : (I'.toGraph (Fstar_sub : Set (Fin I'.edges.length))).Walk x y),
        (I'.toGraph ((Finset.univ.filter (· ∈ p.edges) : Finset _) :
          Set (Fin I'.edges.length))).Reachable x y := by
      intro x y p
      induction p with
      | nil => exact Graph.Reachable.refl (by simp)
      | @cons x z y k hk rest ih =>
        rw [I'.toGraph_isLink_iff] at hk
        have h1 : (I'.toGraph ((Finset.univ.filter (· ∈ (Graph.Walk.cons k
            ((I'.toGraph_isLink_iff _ _ _ _).2 hk) rest).edges) : Finset _) :
            Set _)).IsLink k x z := by
          rw [I'.toGraph_isLink_iff]
          exact ⟨by simp, hk.2⟩
        obtain ⟨wr, -⟩ := ih.exists_isPath
        have hle : I'.toGraph ((Finset.univ.filter (· ∈ rest.edges) : Finset _) : Set _) ≤
            I'.toGraph ((Finset.univ.filter (· ∈ (Graph.Walk.cons k
              ((I'.toGraph_isLink_iff _ _ _ _).2 hk) rest).edges) : Finset _) : Set _) :=
          I'.toGraph_mono (Finset.coe_subset.2 fun k' hk' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.Walk.edges_cons,
              List.mem_cons] at hk' ⊢
            exact Or.inr hk')
        exact h1.reachable.trans ((wr.mapLe hle).reachable (by simp))
    have hreach1 : (I'.toGraph (E1 : Set _)).Reachable (I'.srcFin hI'_valid)
        (I'.dstFin hI'_valid) := hwalk_sub p1
    have hreach2 : (I'.toGraph (E2 : Set _)).Reachable (I'.srcFin hI'_valid)
        (I'.dstFin hI'_valid) := hwalk_sub p2
    have hwalk_edge_link : ∀ {x y : Fin I.numVerts}
        (p : (I'.toGraph (Fstar_sub : Set (Fin I'.edges.length))).Walk x y)
        {k : Fin I'.edges.length}, k ∈ p.edges →
        ∃ a b : Fin I.numVerts,
          (I'.toGraph (Fstar_sub : Set (Fin I'.edges.length))).IsLink k a b ∧
          a ∈ p.support ∧ b ∈ p.support := by
      intro x y p
      induction p with
      | nil => intro _ hk; simp at hk
      | @cons x z y e he rest ih =>
        intro k hk
        rw [Graph.Walk.edges_cons, List.mem_cons] at hk
        rcases hk with rfl | hkr
        · exact ⟨x, z, he, by simp, by simp [rest.start_mem_support]⟩
        · obtain ⟨a, b, hlk, ha, hb⟩ := ih hkr
          exact ⟨a, b, hlk, by simp [ha], by simp [hb]⟩
    have hE1_sub : E1 ⊆ Fstar_sub := by
      intro k hk
      obtain ⟨x, y, hlk, -, -⟩ := hwalk_edge_link p1 (Finset.mem_filter.1 hk).2
      exact (I'.toGraph_isLink_iff _ _ _ _).1 hlk |>.1
    have hE2_sub : E2 ⊆ Fstar_sub := by
      intro k hk
      obtain ⟨x, y, hlk, -, -⟩ := hwalk_edge_link p2 (Finset.mem_filter.1 hk).2
      exact (I'.toGraph_isLink_iff _ _ _ _).1 hlk |>.1
    -- `I'.actCost E1 + I'.actCost E2 ≤ I'.actCost Fstar_sub` since `p1, p2` are internally
    -- disjoint and costs at `s, t` are `0` in `I'`.
    have hE12_sum : I'.actCost E1 + I'.actCost E2 ≤ I'.actCost Fstar_sub := by
      rw [I'.actCost_eq_sum, I'.actCost_eq_sum, I'.actCost_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have hzero_if_not_sup : ∀ (p : (I'.toGraph (Fstar_sub : Set _)).Walk
            (I'.srcFin hI'_valid) (I'.dstFin hI'_valid)),
          w ∉ p.support → I'.levelAt (Finset.univ.filter (· ∈ p.edges)) w = 0 := by
        intro p hw_not
        apply Nat.le_zero.1
        rw [I'.levelAt_le_iff]
        intro k hk
        obtain ⟨x, y, hlk, hx_sup, hy_sup⟩ := hwalk_edge_link p (Finset.mem_filter.1 hk).2
        obtain ⟨-, hends⟩ := (I'.toGraph_isLink_iff _ _ _ _).1 hlk
        have hne_u : w.val ≠ I'.edges[k].u := fun heq => by
          rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hw_not (Fin.ext (heq.trans h1.symm) ▸ hx_sup)
          · exact hw_not (Fin.ext (heq.trans h2.symm) ▸ hy_sup)
        have hne_v : w.val ≠ I'.edges[k].v := fun heq => by
          rcases hends with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hw_not (Fin.ext (heq.trans h2.symm) ▸ hy_sup)
          · exact hw_not (Fin.ext (heq.trans h1.symm) ▸ hx_sup)
        rw [ActivationEdge.costAt_of_ne _ hne_u hne_v]
      by_cases h1 : w ∈ p1.support
      · by_cases h2 : w ∈ p2.support
        · rcases (Graph.Walk.internallyDisjoint_def.1 hid) w h1 h2 with rfl | rfl
          · have hz1 : I'.levelAt E1 (I'.srcFin hI'_valid) = 0 := by
              apply Nat.le_zero.1; rw [I'.levelAt_le_iff]
              intro k _; exact Nat.le_of_eq (zeroEndsInstance_costAt_ends k).1
            have hz2 : I'.levelAt E2 (I'.srcFin hI'_valid) = 0 := by
              apply Nat.le_zero.1; rw [I'.levelAt_le_iff]
              intro k _; exact Nat.le_of_eq (zeroEndsInstance_costAt_ends k).1
            omega
          · have hz1 : I'.levelAt E1 (I'.dstFin hI'_valid) = 0 := by
              apply Nat.le_zero.1; rw [I'.levelAt_le_iff]
              intro k _; exact Nat.le_of_eq (zeroEndsInstance_costAt_ends k).2
            have hz2 : I'.levelAt E2 (I'.dstFin hI'_valid) = 0 := by
              apply Nat.le_zero.1; rw [I'.levelAt_le_iff]
              intro k _; exact Nat.le_of_eq (zeroEndsInstance_costAt_ends k).2
            omega
        · rw [hzero_if_not_sup p2 h2, Nat.add_zero]
          exact I'.levelAt_mono hE1_sub w
      · rw [hzero_if_not_sup p1 h1, Nat.zero_add]
        exact I'.levelAt_mono hE2_sub w
    have hreach_univ : (I'.toGraph Set.univ).Reachable (I'.srcFin hI'_valid)
        (I'.dstFin hI'_valid) := by
      obtain ⟨w1, -⟩ := hreach1.exists_isPath
      exact (w1.mapLe (I'.toGraph_mono (Set.subset_univ _))).reachable (by simp)
    cases hP : solveActivationPath I' with
    | none => exact ((solveActivationPath_spec hI'_valid).2 hP hreach_univ).elim
    | some P_sub =>
      obtain ⟨hreachP, hoptP⟩ := (solveActivationPath_spec hI'_valid).1 P_sub hP
      have h2P : 2 * I'.actCost (I'.edgeFinset P_sub) ≤ I'.actCost Fstar_sub := by
        have h1 := hoptP E1 hreach1
        have h2 := hoptP E2 hreach2
        omega
      set P_norm := I'.normalizeEdges P_sub
      let A' : AugInstance := ⟨I', P_norm⟩
      have hzero_eq' : A'.zeroSet = I'.edgeFinset P_sub := by
        ext k
        rw [AugInstance.mem_zeroSet]
        change k.val ∈ I'.normalizeEdges P_sub ↔ k ∈ I'.edgeFinset P_sub
        rw [← I'.mem_edgeFinset, I'.edgeFinset_normalizeEdges]
      have hA'_valid : A'.Valid :=
        ⟨hI'_valid, fun _ hi => I'.lt_of_mem_normalizeEdges hi, hzero_eq'.symm ▸ hreachP⟩
      let F_diff := Fstar_sub \ A'.zeroSet
      have hFdiff_feas : A'.IsFeasible hA'_valid F_diff := by
        rw [A'.isFeasible_iff]
        refine ⟨Finset.sdiff_disjoint, ?_⟩
        exact h2dp_sub.mono (I'.toGraph_mono (Finset.coe_subset.2
          (by intro k hk; by_cases h0 : k ∈ A'.zeroSet
              · exact Finset.mem_union_left _ h0
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h0⟩))))
      cases hF : augSolve A' with
      | none => exact ((haug A' hA'_valid).2 hF F_diff hFdiff_feas).elim
      | some F_sub =>
        obtain ⟨-, hoptF⟩ := (haug A' hA'_valid).1 F_sub hF
        have hF_le : I'.actCost (I'.edgeFinset F_sub) ≤ I'.actCost Fstar_sub :=
          (hoptF F_diff hFdiff_feas).trans (I'.actCost_mono Finset.sdiff_subset)
        let origL := liftZeroEnds I pairs (P_norm ++ F_sub)
        have hmem_cand : some (I.actCostList origL, origL) ∈ cands := by
          simp only [cands, List.mem_flatMap, List.mem_map]
          refine ⟨l_s, mem_levelsAt_of_levelAt I Fstar (I.srcFin hI),
            l_t, mem_levelsAt_of_levelAt I Fstar (I.dstFin hI), ?_⟩
          unfold approxTwoDPStep
          dsimp only
          change (solveActivationPath I').elim none (fun P_sub =>
            let P_norm := I'.normalizeEdges P_sub
            (augSolve ⟨I', P_norm⟩).map fun F_sub =>
              let origL := liftZeroEnds I pairs (P_norm ++ F_sub)
              (I.actCostList origL, origL)) = some (I.actCostList origL, origL)
          rw [hP]
          simp only [Option.elim_some]
          change (augSolve A').map _ = _
          rw [hF]
          rfl
        have hlift_spec := liftZeroEnds_spec (l_u := l_s) (l_v := l_t)
          hI.s_lt hI.t_lt (P_norm ++ F_sub)
        have hcost_orig : I.actCost (I.edgeFinset origL) ≤
            l_s + l_t + I'.actCost (I'.edgeFinset (P_norm ++ F_sub)) := by
          rw [I.actCost_eq_sum, I'.actCost_eq_sum]
          have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun w : Fin I.numVerts => w.val = I.s ∨ w.val = I.t)
            (fun w => I.levelAt (I.edgeFinset origL) w)).symm
          have hpair_set : Finset.univ.filter (fun w : Fin I.numVerts =>
              w.val = I.s ∨ w.val = I.t) = {I.srcFin hI, I.dstFin hI} := by
            ext w; simp [Fin.ext_iff]
          rw [hpair_set, Finset.sum_pair (fun h => hI.s_ne_t (congrArg Fin.val h))] at hsplit
          have hrest_le : ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
                ¬ (w.val = I.s ∨ w.val = I.t)), I.levelAt (I.edgeFinset origL) w ≤
              I'.actCost (I'.edgeFinset (P_norm ++ F_sub)) := by
            rw [I'.actCost_eq_sum]
            calc ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
                    ¬ (w.val = I.s ∨ w.val = I.t)), I.levelAt (I.edgeFinset origL) w
                ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
                    ¬ (w.val = I.s ∨ w.val = I.t)),
                    I'.levelAt (I'.edgeFinset (P_norm ++ F_sub)) w := by
                  refine Finset.sum_le_sum fun w hw => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hw
                  exact hlift_spec.2.2.2 w hw.1 hw.2
              _ ≤ ∑ w : Fin I.numVerts, I'.levelAt (I'.edgeFinset (P_norm ++ F_sub)) w :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have hls : I.levelAt (I.edgeFinset origL) (I.srcFin hI) ≤ l_s := hlift_spec.2.1
          have hlt : I.levelAt (I.edgeFinset origL) (I.dstFin hI) ≤ l_t := hlift_spec.2.2.1
          rw [← I'.actCost_eq_sum]
          omega
        have hunion_sub : I'.edgeFinset (P_norm ++ F_sub) =
            I'.edgeFinset P_sub ∪ I'.edgeFinset F_sub := by
          ext k
          simp only [Finset.mem_union, ActivationInstance.mem_edgeFinset, List.mem_append]
          have hnorm : k.val ∈ P_norm ↔ k.val ∈ P_sub := by
            dsimp only [P_norm]
            rw [← I'.mem_edgeFinset, I'.edgeFinset_normalizeEdges, I'.mem_edgeFinset]
          rw [hnorm]
        have hcost_PF : I'.actCost (I'.edgeFinset (P_norm ++ F_sub)) ≤
            I'.actCost (I'.edgeFinset P_sub) + I'.actCost (I'.edgeFinset F_sub) := by
          rw [hunion_sub]; exact I'.actCost_union_le _ _
        have hproj_cost' : I'.actCost Fstar_sub + l_s + l_t ≤ I.actCost Fstar := hproj_cost
        refine ⟨I.actCostList origL, origL, hmem_cand, ?_⟩
        rw [I.actCostList_eq_actCost]
        omega
  have hfold := foldl_betterBF_spec cands none
  constructor
  · intro L hsol
    unfold approxTwoDPFromAug at hsol
    dsimp only at hsol
    cases hbest : cands.foldl betterBF none with
    | none => simp [cands, hbest] at hsol
    | some z =>
      simp only [cands, hbest, Option.map_some, Option.some.injEq] at hsol
      rcases hfold.1 z hbest with hnone | hmem
      · cases hnone
      · obtain ⟨hfeas, hcz⟩ := hcand_feas z.1 z.2 hmem
        refine ⟨hsol ▸ hfeas, fun Fstar hFstar => ?_⟩
        obtain ⟨c, origL, hc_mem, hc_bound⟩ := hcand_approx Fstar hFstar
        obtain ⟨z', hz', hle⟩ := hfold.2 c origL (Or.inr hc_mem)
        rw [hbest] at hz'
        rcases Option.some.inj hz' with rfl
        rw [← hsol, ← hcz]
        omega
  · intro hnone Fstar hFstar
    obtain ⟨c, origL, hc_mem, -⟩ := hcand_approx Fstar hFstar
    obtain ⟨z, hz, -⟩ := hfold.2 c origL (Or.inr hc_mem)
    unfold approxTwoDPFromAug at hnone
    simp [cands, hz] at hnone

/-! ### Polynomial-time certificates for `zeroEndsPairs`, `liftZeroEnds`, `approxTwoDPFromAug` -/

/-- Polynomial-time certificate for `zeroEndsPairs`. -/
theorem computableInPolyTime_zeroEndsPairs :
    ComputableInPolyTime
      (fun p : ActivationInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        zeroEndsPairs p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encActivationInstance (encPair (encPair encUnary encUnary) (encPair encNat encNat)))
      (encList (encPair encActivationEdge encUnary)) := by
  unfold zeroEndsPairs
  let encU := encPair encUnary encUnary
  let encL := encPair encNat encNat
  let encUL := encPair encU encL
  let encPar := encPair encActivationInstance encUL
  let encEP := encPair encActivationEdge encUnary
  have hfilt : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ActivationEdge × ℕ) =>
        zeroEndsFilter q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair encUL encEP) (encList encEP) := by
    unfold zeroEndsFilter
    dsimp only
    let encQ := encPair encUL encEP
    have hu : ComputableInPolyTime (fun q => q.1.1.1) encQ encUnary :=
      (fst encUnary encUnary).comp ((fst encU encL).comp (fst encUL encEP))
    have hv : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary :=
      (snd encUnary encUnary).comp ((fst encU encL).comp (fst encUL encEP))
    have hlu : ComputableInPolyTime (fun q => q.1.2.1) encQ encNat :=
      (fst encNat encNat).comp ((snd encU encL).comp (fst encUL encEP))
    have hlv : ComputableInPolyTime (fun q => q.1.2.2) encQ encNat :=
      (snd encNat encNat).comp ((snd encU encL).comp (fst encUL encEP))
    have he : ComputableInPolyTime (fun q => q.2.1) encQ encActivationEdge :=
      (fst encActivationEdge encUnary).comp (snd encUL encEP)
    have hidx : ComputableInPolyTime (fun q => q.2.2) encQ encUnary :=
      (snd encActivationEdge encUnary).comp (snd encUL encEP)
    have heu := encActivationEdge_u_polyTime he
    have hev := encActivationEdge_v_polyTime he
    have hbud := bool_and'
      (binary_le' (computableInPolyTime_activationEdge_costAt.comp (he.prod hu)) hlu)
      (binary_le' (computableInPolyTime_activationEdge_costAt.comp (he.prod hv)) hlv)
    have hcu := ite' (bool_or' (unary_beq heu hu) (unary_beq heu hv)) (const 0)
      (encActivationEdge_costU_polyTime he)
    have hcv := ite' (bool_or' (unary_beq hev hu) (unary_beq hev hv)) (const 0)
      (encActivationEdge_costV_polyTime he)
    exact ite' hbud (cons' ((encActivationEdge_mk_polyTime heu hev hcu hcv).prod hidx) (const []))
      (const [])
  have hez : ComputableInPolyTime (fun p => p.1.edges.zipIdx) encPar (encList encEP) :=
    (ComputableInPolyTime.zipIdx encActivationEdge).comp
      (encActivationInstance_edges_polyTime (fst encActivationInstance encUL))
  exact flatMapWith hfilt (snd encActivationInstance encUL) hez

/-- Polynomial-time certificate for `liftZeroEnds`. -/
theorem computableInPolyTime_liftZeroEnds :
    ComputableInPolyTime
      (fun q : (ActivationInstance × List (ActivationEdge × ℕ)) × List ℕ =>
        liftZeroEnds q.1.1 q.1.2 q.2)
      (encPair (encPair encActivationInstance (encList (encPair encActivationEdge encUnary)))
        encEdgeList)
      encEdgeList := by
  unfold liftZeroEnds
  let encEP := encPair encActivationEdge encUnary
  let encP := encPair encActivationInstance (encList encEP)
  let encQ := encPair encP encEdgeList
  have hI : ComputableInPolyTime (fun q => q.1.1) encQ encActivationInstance :=
    (fst encActivationInstance (encList encEP)).comp (fst encP encEdgeList)
  have hpairs : ComputableInPolyTime (fun q => q.1.2) encQ (encList encEP) :=
    (snd encActivationInstance (encList encEP)).comp (fst encP encEdgeList)
  have hL : ComputableInPolyTime (fun q => q.2) encQ encEdgeList := snd encP encEdgeList
  have hfilt : ComputableInPolyTime (fun q => q.2.filter fun i => decide (i < q.1.2.length))
      encQ encEdgeList :=
    filterWith
      (unary_lt' (snd (encList encEP) encUnary)
        ((ComputableInPolyTime.length encEP).comp (fst (encList encEP) encUnary)))
      hpairs hL
  have hmap : ComputableInPolyTime
      (fun q => (q.2.filter fun i => decide (i < q.1.2.length)).map fun i =>
        (q.1.2.getD i (defaultActEdge, 0)).2)
      encQ encEdgeList :=
    mapWith
      ((snd encActivationEdge encUnary).comp
        (listGetDWithInput (fst (encList encEP) encUnary) (snd (encList encEP) encUnary)
          (defaultActEdge, 0)))
      hpairs hfilt
  exact computableInPolyTime_normalizeEdges.comp (hI.prod hmap)

private theorem computableInPolyTime_foldl_betterBF :
    ComputableInPolyTime (fun l : List (Option (ℕ × List ℕ)) => l.foldl betterBF none)
      (encList encBFEntry) encBFEntry := by
  let stepFn : List (Option (ℕ × List ℕ)) → Option (ℕ × List ℕ) →
      Option (ℕ × List ℕ) → Option (ℕ × List ℕ) := fun _ acc x => betterBF acc x
  have hstep : ComputableInPolyTime
      (fun q : (List (Option (ℕ × List ℕ)) × Option (ℕ × List ℕ)) × Option (ℕ × List ℕ) =>
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encBFEntry) encBFEntry) encBFEntry) encBFEntry :=
    computableInPolyTime_betterBF.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  let boundFn : List (Option (ℕ × List ℕ)) → ℕ := fun l => (encList encBFEntry l).length + 1
  have hpoly : PolyBounded (fun l => (encList encBFEntry l).length) boundFn :=
    PolyBounded.self.add (.const 1)
  refine (foldlWith_spec (encA := encBFEntry) (step := stepFn) id' id' (const none) hstep
    (invariant := fun l _ acc => (encBFEntry acc).length ≤ boundFn l)
    (fun l => by simp [boundFn]) ?_ hpoly (fun _ _ _ _ h => h)).1
  intro l consumed acc x hpref hacc
  have hmem : x ∈ l := hpref.subset (by simp)
  dsimp only [stepFn]
  cases hres : betterBF acc x with
  | none => simp [boundFn]
  | some z =>
    rcases betterBF_eq_some_iff hres with h1 | h2
    · rw [← h1]; exact hacc
    · rw [← h2]
      exact (length_le_encList_of_mem encBFEntry hmem).trans (Nat.le_succ _)

/-- Polynomial-time Turing reduction certificate for `approxTwoDPFromAug`. -/
theorem computableInPolyTime_approxTwoDPFromAug
    {augSolve : AugInstance → Option (List ℕ)}
    (haug : ComputableInPolyTime augSolve encAugInstance encOptEdgeList) :
    ComputableInPolyTime (approxTwoDPFromAug augSolve) encActivationInstance encOptEdgeList := by
  unfold approxTwoDPFromAug
  dsimp only
  let encEP := encPair encActivationEdge encUnary
  have hstep : ComputableInPolyTime
      (fun p : (ActivationInstance × ℕ) × ℕ => approxTwoDPStep augSolve p.1.1 p.1.2 p.2)
      (encPair (encPair encActivationInstance encNat) encNat) encBFEntry := by
    unfold approxTwoDPStep
    dsimp only
    let encP := encPair (encPair encActivationInstance encNat) encNat
    have hI : ComputableInPolyTime (fun p => p.1.1) encP encActivationInstance :=
      (fst encActivationInstance encNat).comp (fst _ encNat)
    have hls : ComputableInPolyTime (fun p => p.1.2) encP encNat :=
      (snd encActivationInstance encNat).comp (fst _ encNat)
    have hlt : ComputableInPolyTime (fun p => p.2) encP encNat := snd _ encNat
    have hs := encActivationInstance_s_polyTime hI
    have ht := encActivationInstance_t_polyTime hI
    have hpairs : ComputableInPolyTime
        (fun p => zeroEndsPairs p.1.1 p.1.1.s p.1.1.t p.1.2 p.2) encP (encList encEP) :=
      computableInPolyTime_zeroEndsPairs.comp (hI.prod ((hs.prod ht).prod (hls.prod hlt)))
    have hI' : ComputableInPolyTime
        (fun p => (⟨p.1.1.numVerts,
          (zeroEndsPairs p.1.1 p.1.1.s p.1.1.t p.1.2 p.2).map Prod.fst,
          p.1.1.s, p.1.1.t⟩ : ActivationInstance))
        encP encActivationInstance :=
      encActivationInstance_mk_polyTime
        (encActivationInstance_numVerts_polyTime hI)
        ((ComputableInPolyTime.map (fst encActivationEdge encUnary)).comp hpairs)
        hs ht
    have hP := computableInPolyTime_solveActivationPath.comp hI'
    have hbody1 : ComputableInPolyTime
        (fun q : ((ActivationInstance × ℕ) × ℕ) × List ℕ =>
          let pairs := zeroEndsPairs q.1.1.1 q.1.1.1.s q.1.1.1.t q.1.1.2 q.1.2
          let I' : ActivationInstance :=
            ⟨q.1.1.1.numVerts, pairs.map Prod.fst, q.1.1.1.s, q.1.1.1.t⟩
          let P_norm := I'.normalizeEdges q.2
          (augSolve ⟨I', P_norm⟩).map fun F_sub =>
            let origL := liftZeroEnds q.1.1.1 pairs (P_norm ++ F_sub)
            (q.1.1.1.actCostList origL, origL))
        (encPair encP encEdgeList) encBFEntry := by
      let encQ := encPair encP encEdgeList
      have hq1 : ComputableInPolyTime (fun q => q.1) encQ encP := fst encP encEdgeList
      have hq2 : ComputableInPolyTime (fun q => q.2) encQ encEdgeList := snd encP encEdgeList
      have hI'Q := hI'.comp hq1
      have hPnorm := computableInPolyTime_normalizeEdges.comp (hI'Q.prod hq2)
      have haugQ := haug.comp (encAugInstance_mk_polyTime hI'Q hPnorm)
      have hbody2 : ComputableInPolyTime
          (fun r : (((ActivationInstance × ℕ) × ℕ) × List ℕ) × List ℕ =>
            let pairs := zeroEndsPairs r.1.1.1.1 r.1.1.1.1.s r.1.1.1.1.t r.1.1.1.2 r.1.1.2
            let I' : ActivationInstance :=
              ⟨r.1.1.1.1.numVerts, pairs.map Prod.fst, r.1.1.1.1.s, r.1.1.1.1.t⟩
            let P_norm := I'.normalizeEdges r.1.2
            let origL := liftZeroEnds r.1.1.1.1 pairs (P_norm ++ r.2)
            (r.1.1.1.1.actCostList origL, origL))
          (encPair encQ encEdgeList) (encPair encNat encEdgeList) := by
        let encR := encPair encQ encEdgeList
        have hr1 : ComputableInPolyTime (fun r => r.1) encR encQ := fst encQ encEdgeList
        have hr2 : ComputableInPolyTime (fun r => r.2) encR encEdgeList := snd encQ encEdgeList
        have hIR := (hI.comp hq1).comp hr1
        have hpairsR := (hpairs.comp hq1).comp hr1
        have happ := (ComputableInPolyTime.listAppend encUnary).comp ((hPnorm.comp hr1).prod hr2)
        have horigL := computableInPolyTime_liftZeroEnds.comp ((hIR.prod hpairsR).prod happ)
        exact (computableInPolyTime_actCostList.comp (hIR.prod horigL)).prod horigL
      exact optionMapWithInput haugQ hbody2
    exact optionElimWithInput hP (const none) hbody1
  have hinner : ComputableInPolyTime
      (fun q : ActivationInstance × ℕ =>
        (levelsAt q.1 q.1.t).map fun l_t => approxTwoDPStep augSolve q.1 q.2 l_t)
      (encPair encActivationInstance encNat) (encList encBFEntry) := by
    have hltList : ComputableInPolyTime (fun q : ActivationInstance × ℕ => levelsAt q.1 q.1.t)
        (encPair encActivationInstance encNat) (encList encNat) :=
      computableInPolyTime_levelsAt.comp
        ((fst encActivationInstance encNat).prod
          (encActivationInstance_t_polyTime (fst encActivationInstance encNat)))
    exact mapWith hstep id' hltList
  have hlsList : ComputableInPolyTime (fun I : ActivationInstance => levelsAt I I.s)
      encActivationInstance (encList encNat) :=
    computableInPolyTime_levelsAt.comp (id'.prod (encActivationInstance_s_polyTime id'))
  have hcands := flatMapWith hinner id' hlsList
  exact optionMapWithInput (computableInPolyTime_foldl_betterBF.comp hcands)
    ((snd encNat encEdgeList).comp (snd _ _))

/-- **Lemma 1 (`\label{l:folk}`, lines 184–186)**: If *Activation 2-DP Augmentation* admits an
exact polynomial-time algorithm, then *Activation 2-DP* admits a polynomial-time
`1.5`-approximation (`3/2`) algorithm. -/
theorem admitsPolyTimeApproxTwoDP_of_aug :
    AdmitsPolyTimeExactAug → AdmitsPolyTimeApproxTwoDP 3 2 := by
  intro haug
  obtain ⟨augSolve, hpoly, hspec⟩ := admitsPolyTimeExactAug_iff.1 haug
  exact admitsPolyTimeApproxTwoDP_iff 3 2 |>.2
    ⟨approxTwoDPFromAug augSolve,
      computableInPolyTime_approxTwoDPFromAug hpoly,
      fun _ hI => approxTwoDPFromAug_spec hspec hI⟩

end Papers.arxiv_2307_12646
