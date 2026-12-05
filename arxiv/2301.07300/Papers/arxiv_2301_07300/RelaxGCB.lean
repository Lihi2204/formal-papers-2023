module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiongzhi Zheng, Mingming Jin, Kun He, "Two
   New Upper Bounds for the Maximum k-plex Problem", arXiv:2301.07300,
   https://arxiv.org/abs/2301.07300. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07300.Defs
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The RelaxGCB Bound (Section 3)

This module formalizes Section 3 (`sec-RelaxGCB1`, `sec-RelaxColoring`) of Jiongzhi Zheng,
Mingming Jin, and Kun He, *Two New Upper Bounds for the Maximum $k$-plex Problem*
(`arXiv:2301.07300`).

## Main definitions

* `Papers.arxiv_2301_07300.tisub` and `tisubComp`: the Tighter Independent Set Upper Bound
  $\mathrm{TISUB}(I, S)$ (`main.tex:329, 346`).
* `Papers.arxiv_2301_07300.IsConflictVertex` (`definition-CV`, `main.tex:358-361`) and
  `Papers.arxiv_2301_07300.IsLooseVertex` (`definition-SV`, `main.tex:363-366`).
* `Papers.arxiv_2301_07300.Rule1Cond` (`main.tex:376`) and
  `Papers.arxiv_2301_07300.Rule2Cond` (`main.tex:395`).
* `Papers.arxiv_2301_07300.tryColor`: Algorithm 2 (`alg-TryColor`, `main.tex:463-491`).
* `Papers.arxiv_2301_07300.relaxColoring`: Algorithm 1 (`alg-RelaxColoring`,
  `main.tex:447-460`).
* `Papers.arxiv_2301_07300.tryColorIntersectOps` and `relaxColoringIntersectOps`: exact
  neighborhood-intersection operation counts matching the $O(|C| \cdot T)$ and
  $O(|C|^2 \cdot T)$ complexity bounds (`main.tex:497`).

## Main results

* `Papers.arxiv_2301_07300.tisub_eq_sorted_max`: order-independent `tisub` coincides with
  $\max \{ i \in \{1, \dots, |I|\} \mid \delta_k^-(S, v_i) \ge i \}$ for any non-ascending
  ordering of $I$ (`main.tex:329`).
* `Papers.arxiv_2301_07300.lemma_tisub` and `lemma_tisub_sorted`: Lemma 1 (TISUB,
  `lemma-RelaxGCB1`, `main.tex:326-330`).
* `Papers.arxiv_2301_07300.tisub_le_gcb`: $\mathrm{TISUB}(I, S) \le \min\{|I|, k\}$
  (`main.tex:346`).
* `Papers.arxiv_2301_07300.lemma_rule1_general` and `lemma_rule1`: Lemma 2 (`lemma-R1`,
  `main.tex:379-384`), together with `rule1_added_card_le` (`main.tex:412`).
* `Papers.arxiv_2301_07300.lemma_rule2`: Lemma 3 (`lemma-R2`, `main.tex:398-403`).
* `Papers.arxiv_2301_07300.tryColor_sound`, `relaxColoring_sound`, and
  `omegaK_le_relaxColoring`: termination and soundness of Algorithms 1 and 2.
* `Papers.arxiv_2301_07300.tryColorIntersectOps_le` and `relaxColoringIntersectOps_le`:
  complexity bounds (`main.tex:497`).
-/

public section

namespace Papers.arxiv_2301_07300

variable {V : Type*}

/-! ### Section 3.1: A Tighter Upper Bound for Independent Sets (TISUB) -/

/-- The Tighter Independent Set Upper Bound $\mathrm{TISUB}(I, S)$ (`main.tex:329, 346`),
defined order-independently as the largest $m \le |I|$ such that at least $m$ vertices
$v \in I$ satisfy $\delta_k^-(S, v) \ge m$. See `tisub_eq_sorted_max` for equivalence with
$\max \{ i \in \{1, \dots, |I|\} \mid \delta_k^-(S, v_i) \ge i \}$. -/
noncomputable def tisub (G : SimpleGraph V) (k : ℕ) (S I : Finset V) : ℕ := by
  classical
  exact ((Finset.range (I.card + 1)).filter
    (fun m ↦ m ≤ (I.filter (fun v ↦ m ≤ deltaMinus G k S v)).card)).sup id

/-- Computable counterpart of `tisub`. -/
@[expose] def tisubComp (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S I : Finset V) : ℕ :=
  ((Finset.range (I.card + 1)).filter
    (fun m ↦ m ≤ (I.filter (fun v ↦ m ≤ deltaMinusComp G k S v)).card)).sup id

/-- `tisubComp` equals `tisub`. -/
@[simp]
theorem tisubComp_eq_tisub (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S I : Finset V) :
    tisubComp G k S I = tisub G k S I := by
  unfold tisubComp tisub
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, deltaMinusComp_eq_deltaMinus]

/-- Any `m` for which at least `m` vertices in `I` satisfy `m ≤ deltaMinus G k S v` is at
most `tisub G k S I`. -/
theorem le_tisub_of_card_ge {G : SimpleGraph V} {k : ℕ} {S I : Finset V} {m : ℕ}
    (hm : m ≤ ((I : Set V) ∩ { v | m ≤ deltaMinus G k S v }).ncard) :
    m ≤ tisub G k S I := by
  classical
  have hcard_eq : ((I : Set V) ∩ { v | m ≤ deltaMinus G k S v }).ncard =
      (I.filter (fun v ↦ m ≤ deltaMinus G k S v)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  rw [hcard_eq] at hm
  have hm_le : m ≤ I.card := le_trans hm (Finset.card_filter_le I _)
  unfold tisub
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩)

/-- `tisub G k S I` itself satisfies the defining count condition. -/
theorem tisub_spec (G : SimpleGraph V) (k : ℕ) (S I : Finset V) :
    tisub G k S I ≤
      ((I : Set V) ∩ { v | tisub G k S I ≤ deltaMinus G k S v }).ncard := by
  classical
  have hcard_eq : ∀ m : ℕ, ((I : Set V) ∩ { v | m ≤ deltaMinus G k S v }).ncard =
      (I.filter (fun v ↦ m ≤ deltaMinus G k S v)).card := by
    intro m
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  rw [hcard_eq]
  let F := (Finset.range (I.card + 1)).filter
    (fun m ↦ m ≤ (I.filter (fun v ↦ m ≤ deltaMinus G k S v)).card)
  have h0 : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Nat.zero_le _⟩
  have hne : F.Nonempty := ⟨0, h0⟩
  have hmem : F.sup id ∈ F := by
    obtain ⟨m, hmF, hmax⟩ := Finset.exists_max_image F id hne
    have hsup : F.sup id = m := le_antisymm (Finset.sup_le fun x hx ↦ hmax x hx)
      (Finset.le_sup (f := id) hmF)
    rwa [hsup]
  have htisub : tisub G k S I = F.sup id := by
    unfold tisub
    congr 1
  rw [htisub]
  exact (Finset.mem_filter.mp hmem).2

/-- `tisub G k S I` is bounded above by `I.card` (`main.tex:346`). -/
theorem tisub_le_card (G : SimpleGraph V) (k : ℕ) (S I : Finset V) :
    tisub G k S I ≤ I.card := by
  classical
  unfold tisub
  refine Finset.sup_le fun m hm ↦ ?_
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  dsimp only [id]
  omega

/-- `tisub G k S I` is bounded above by `k` (`main.tex:346`). -/
theorem tisub_le_k (G : SimpleGraph V) (k : ℕ) (S I : Finset V) :
    tisub G k S I ≤ k := by
  classical
  by_cases hpos : 0 < tisub G k S I
  · have hspec := tisub_spec G k S I
    have hcard_pos : 0 < ((I : Set V) ∩ { v | tisub G k S I ≤ deltaMinus G k S v }).ncard :=
      lt_of_lt_of_le hpos hspec
    have hne : ((I : Set V) ∩ { v | tisub G k S I ≤ deltaMinus G k S v }).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.mp hcard_pos)
    rcases hne with ⟨v, _, hv⟩
    exact le_trans hv (deltaMinus_le_k G k S v)
  · omega

/-- TISUB is never worse than the Graph Color Bound `min I.card k` (`main.tex:346`). -/
theorem tisub_le_gcb (G : SimpleGraph V) (k : ℕ) (S I : Finset V) :
    tisub G k S I ≤ min I.card k :=
  le_min (tisub_le_card G k S I) (tisub_le_k G k S I)

/-- `tisub` of the empty set is `0`. -/
@[simp]
theorem tisub_empty (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    tisub G k S ∅ = 0 :=
  Nat.eq_zero_of_le_zero (tisub_le_card G k S ∅)

/-- Exact equivalence with the sorted formula of Lemma 1 (`main.tex:329`): for any enumeration
`v : Fin I.card ≃ I` in non-ascending order of `deltaMinus G k S`, `tisub G k S I` equals
$\max \{ i \in \{1, \dots, |I|\} \mid \delta_k^-(S, v_i) \ge i \}$ (defaulting to `0` when
no index satisfies the inequality). -/
theorem tisub_eq_sorted_max (G : SimpleGraph V) (k : ℕ) (S I : Finset V)
    (v : Fin I.card ≃ I)
    (hsort : ∀ i j : Fin I.card, i ≤ j →
      deltaMinus G k S (v j).1 ≤ deltaMinus G k S (v i).1) :
    tisub G k S I =
      ((Finset.univ : Finset (Fin I.card)).filter
        (fun i ↦ i.1 + 1 ≤ deltaMinus G k S (v i).1)).sup (fun i ↦ i.1 + 1) := by
  classical
  apply le_antisymm
  · by_cases hzero : tisub G k S I = 0
    · simp [hzero]
    · have htpos : 0 < tisub G k S I := Nat.pos_of_ne_zero hzero
      have htle : tisub G k S I ≤ I.card := tisub_le_card G k S I
      let idx : Fin I.card := ⟨tisub G k S I - 1, by omega⟩
      have hidx_val : idx.1 + 1 = tisub G k S I := by
        dsimp [idx]
        omega
      have hgood : idx.1 + 1 ≤ deltaMinus G k S (v idx).1 := by
        by_contra hlt
        push Not at hlt
        have hspec := tisub_spec G k S I
        let goodI : Finset V := I.filter (fun u ↦ tisub G k S I ≤ deltaMinus G k S u)
        have hcard_eq : ((I : Set V) ∩ { u | tisub G k S I ≤ deltaMinus G k S u }).ncard =
            ((Finset.univ : Finset (Fin I.card)).filter
              (fun j ↦ tisub G k S I ≤ deltaMinus G k S (v j).1)).card := by
          have hset : ((I : Set V) ∩ { u | tisub G k S I ≤ deltaMinus G k S u }) =
              (goodI : Set V) := by
            ext u
            simp [goodI]
          rw [hset, Set.ncard_coe_finset]
          refine Finset.card_bij (fun (u : V) (hu : u ∈ goodI) ↦
              v.symm ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
          · intro u hu
            have hu' := Finset.mem_filter.mp hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa using hu'.2
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 := congrArg (fun x ↦ (v x).1) heq
            simpa using h1
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            refine ⟨(v j).1, Finset.mem_filter.mpr ⟨(v j).2, hj'⟩, ?_⟩
            simp
        rw [hcard_eq] at hspec
        have hsub : (Finset.univ : Finset (Fin I.card)).filter
            (fun j ↦ tisub G k S I ≤ deltaMinus G k S (v j).1) ⊆
            (Finset.univ : Finset (Fin I.card)).filter (fun j ↦ j < idx) := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j, ?_⟩
          by_contra hge
          push Not at hge
          have hle := hsort idx j hge
          omega
        have hlt_card : ((Finset.univ : Finset (Fin I.card)).filter (fun j ↦ j < idx)).card =
            idx.1 := by
          rw [← Finset.card_range idx.1]
          refine Finset.card_bij (fun (j : Fin I.card) _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ heq
            exact Fin.ext heq
          · intro n hn
            have hn' : n < idx.1 := Finset.mem_range.mp hn
            exact ⟨⟨n, lt_trans hn' idx.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        have hbound := le_trans hspec (le_trans (Finset.card_le_card hsub) (le_of_eq hlt_card))
        omega
      rw [← hidx_val]
      exact Finset.le_sup (f := fun i : Fin I.card ↦ i.1 + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hgood⟩)
  · refine Finset.sup_le fun i hi ↦ ?_
    have hi' : i.1 + 1 ≤ deltaMinus G k S (v i).1 := (Finset.mem_filter.mp hi).2
    apply le_tisub_of_card_ge
    let goodI : Finset V := I.filter (fun u ↦ i.1 + 1 ≤ deltaMinus G k S u)
    have hcard_eq : ((I : Set V) ∩ { u | i.1 + 1 ≤ deltaMinus G k S u }).ncard = goodI.card := by
      have hset : ((I : Set V) ∩ { u | i.1 + 1 ≤ deltaMinus G k S u }) = (goodI : Set V) := by
        ext u
        simp [goodI]
      rw [hset, Set.ncard_coe_finset]
    rw [hcard_eq]
    let pref : Finset (Fin I.card) := Finset.univ.filter (fun j ↦ j ≤ i)
    have hpref_card : pref.card = i.1 + 1 := by
      have : pref.card = (Finset.range (i.1 + 1)).card := by
        refine Finset.card_bij (fun (j : Fin I.card) _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          have hle : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ heq
          exact Fin.ext heq
        · intro n hn
          have hn' : n < i.1 + 1 := Finset.mem_range.mp hn
          exact ⟨⟨n, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change n ≤ i.1; omega⟩, rfl⟩
      simpa using this
    have hinj : pref.card ≤ goodI.card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ (v j).1) ?_ ?_
      · intro j hj
        have hji : j ≤ i := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨(v j).2, le_trans hi' (hsort j i hji)⟩
      · intro j₁ _ j₂ _ heq
        exact v.injective (Subtype.ext heq)
    omega

/-- **Lemma 1 (TISUB)** (`lemma-RelaxGCB1`, `main.tex:326-330`):
If `I` is an independent set disjoint from `S`, then `tisub G k S I` is an upper bound on
the number of vertices that `I` can provide for `S`. -/
theorem lemma_tisub {G : SimpleGraph V} {k : ℕ} {S I : Finset V}
    (hdisj : Disjoint S I) (hind : G.IsIndepSet (I : Set V)) :
    IsUpperBoundFor G k S I (tisub G k S I) := by
  classical
  rw [isUpperBoundFor_iff_union hdisj]
  intro A hA hP
  apply le_tisub_of_card_ge
  have hsub : (A : Set V) ⊆ (I : Set V) ∩ { v | A.card ≤ deltaMinus G k S v } := by
    intro v hv
    have hvA : v ∈ A := Finset.mem_coe.mp hv
    refine ⟨Finset.mem_coe.mpr (hA hvA), ?_⟩
    have hno : ∀ u ∈ A, ¬ G.Adj v u := by
      intro u hu hadj
      exact hind (hA hvA) (hA hu) (G.ne_of_adj hadj) hadj
    have hdelta : delta G A v = A.card := delta_eq_card_of_forall_not_adj hno
    have hle := isKPlex_union_delta_le_deltaMinus (hdisj.mono_right hA) hP
      (Finset.mem_union_right S hvA)
    rwa [hdelta] at hle
  have hfin : ((I : Set V) ∩ { v | A.card ≤ deltaMinus G k S v }).Finite :=
    I.finite_toSet.subset Set.inter_subset_left
  calc
    A.card = (A : Set V).ncard := (Set.ncard_coe_finset A).symm
    _ ≤ ((I : Set V) ∩ { v | A.card ≤ deltaMinus G k S v }).ncard :=
      Set.ncard_le_ncard hsub hfin

/-- **Lemma 1 (TISUB, sorted enumeration form)** (`lemma-RelaxGCB1`, `main.tex:326-330`):
verbatim sorted formulation with $I = \{v_1, \dots, v_{|I|}\}$ ordered by non-ascending
$\delta_k^-(S, v_i)$. -/
theorem lemma_tisub_sorted {G : SimpleGraph V} {k : ℕ} {S I : Finset V}
    (hdisj : Disjoint S I) (hind : G.IsIndepSet (I : Set V))
    (v : Fin I.card ≃ I)
    (hsort : ∀ i j : Fin I.card, i ≤ j →
      deltaMinus G k S (v j).1 ≤ deltaMinus G k S (v i).1) :
    IsUpperBoundFor G k S I
      (((Finset.univ : Finset (Fin I.card)).filter
        (fun i ↦ i.1 + 1 ≤ deltaMinus G k S (v i).1)).sup (fun i ↦ i.1 + 1)) := by
  rw [← tisub_eq_sorted_max G k S I v hsort]
  exact lemma_tisub hdisj hind

/-- Over any proper coloring `c` of `G[C]`, summing `tisub` over the color classes yields a
valid upper bound on `C` that is never larger than the GCB sum (`main.tex:346`). -/
theorem tisub_coloring_upperBound {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {k : ℕ} {S C : Finset V} (hdisj : Disjoint S C)
    (c : (G.induce (C : Set V)).Coloring α) :
    let cls : α → Finset V := fun a ↦
      (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).map ⟨Subtype.val, Subtype.val_injective⟩
    IsUpperBoundFor G k S C (∑ a : α, tisub G k S (cls a)) ∧
      (∑ a : α, tisub G k S (cls a)) ≤
        ∑ a : α, min (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).card k := by
  classical
  dsimp only
  let cls : α → Finset V := fun a ↦
    (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hcov : Finset.univ.biUnion cls = C := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_map,
      Finset.mem_filter, Finset.mem_attach, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨x, hx⟩, _, rfl⟩
      exact hx
    · intro hv
      exact ⟨c ⟨v, hv⟩, ⟨v, hv⟩, rfl, rfl⟩
  have hcard : ∀ a : α, (cls a).card = (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).card :=
    fun a ↦ Finset.card_map _
  constructor
  · have hbound : ∀ a ∈ (Finset.univ : Finset α),
        IsUpperBoundFor G k S (cls a) (tisub G k S (cls a)) := by
      intro a _
      have hsub : cls a ⊆ C := by
        intro v hv
        simp only [cls, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
          Function.Embedding.coeFn_mk, true_and] at hv
        rcases hv with ⟨⟨x, hx⟩, _, rfl⟩
        exact hx
      have hind : G.IsIndepSet (cls a : Set V) := by
        intro u hu v hv _ hadj
        simp only [Finset.mem_coe, cls, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
          Function.Embedding.coeFn_mk, true_and] at hu hv
        rcases hu with ⟨⟨u', hu'⟩, hcu, rfl⟩
        rcases hv with ⟨⟨v', hv'⟩, hcv, rfl⟩
        exact c.valid (show (G.induce (C : Set V)).Adj ⟨u', hu'⟩ ⟨v', hv'⟩ from hadj)
          (hcu.trans hcv.symm)
      exact lemma_tisub (hdisj.mono_right hsub) hind
    have hres := isUpperBoundFor_biUnion Finset.univ cls (fun a ↦ tisub G k S (cls a)) hbound
    rwa [hcov] at hres
  · refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← hcard a]
    exact tisub_le_gcb G k S (cls a)

/-- Sharpness of TISUB (`main.tex:334-337`): when `S` is a $k$-plex whose vertices have
enough remaining budget for `tisub G k S I` additional non-neighbors, `tisub G k S I` is
attained by an actual $k$-plex extension `S ∪ A` with `A ⊆ I`. -/
theorem tisub_sharp_of_budget {G : SimpleGraph V} {k : ℕ} {S I : Finset V} [DecidableEq V]
    (hdisj : Disjoint S I) (hS : IsKPlex G k S)
    (hbudget : ∀ u ∈ S, tisub G k S I ≤ deltaMinus G k S u) :
    ∃ A : Finset V, A ⊆ I ∧ A.card = tisub G k S I ∧ IsKPlex G k (S ∪ A) := by
  classical
  let t := tisub G k S I
  let good : Finset V := I.filter (fun v ↦ t ≤ deltaMinus G k S v)
  have hspec : t ≤ good.card := by
    have h := tisub_spec G k S I
    have hEq : ((I : Set V) ∩ { v | t ≤ deltaMinus G k S v }).ncard = good.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [good]
    rwa [hEq] at h
  obtain ⟨A, hAgood, hAcard⟩ := Finset.exists_subset_card_eq hspec
  have hAI : A ⊆ I := Finset.Subset.trans hAgood (Finset.filter_subset _ I)
  refine ⟨A, hAI, hAcard, ?_⟩
  rw [isKPlex_iff]
  intro v hv
  rw [delta_union_disjoint (hdisj.mono_right hAI) v]
  rcases Finset.mem_union.mp hv with hvS | hvA
  · have hSu : delta G S v ≤ k := hS.delta_le hvS
    have hbu : t ≤ k - delta G S v := by
      rw [← deltaMinus_eq_sub]
      exact hbudget v hvS
    have hAu : delta G A v ≤ A.card := delta_le_card G A v
    omega
  · have hgoodv : t ≤ k - delta G S v := by
      rw [← deltaMinus_eq_sub]
      exact (Finset.mem_filter.mp (hAgood hvA)).2
    have hAv : delta G A v ≤ A.card := delta_le_card G A v
    have hle : delta G S v ≤ k := by
      by_cases ht0 : t = 0
      · have hne : 0 < A.card := Finset.card_pos.mpr ⟨v, hvA⟩
        omega
      · omega
    omega

/-! ### Section 3.2: Relax the Independent Sets (Conflict Vertices, Loose Vertices, Rules 1 & 2) -/

/-- **Definition 1 (Conflict Vertex)** (`definition-CV`, `main.tex:358-361`):
a vertex `v ∈ I` that is adjacent to at least one vertex in `I`. -/
def IsConflictVertex (G : SimpleGraph V) (I : Finset V) (v : V) : Prop :=
  v ∈ I ∧ ∃ u ∈ I, G.Adj v u

/-- **Definition 2 (Loose Vertex)** (`definition-SV`, `main.tex:363-366`):
given a vertex set `I` with upper bound `UB`, a vertex `v ∈ I` with `deltaMinus G k S v > UB`. -/
def IsLooseVertex (G : SimpleGraph V) (k : ℕ) (S : Finset V) (UB : ℕ) (I : Finset V) (v : V) :
    Prop :=
  v ∈ I ∧ UB < deltaMinus G k S v

/-- Computable set of conflict vertices in `I`. -/
@[expose] def conflictVertices (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    Finset V :=
  I.filter (fun v ↦ ∃ u ∈ I, G.Adj v u)

/-- Computable set of loose vertices in `I` with respect to `UB`. -/
@[expose] def looseVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (UB : ℕ) (I : Finset V) : Finset V :=
  I.filter (fun v ↦ UB < deltaMinusComp G k S v)

/-- Computable set of vertices in `I` that are either loose (with respect to `UB`) or
conflict in `I`. -/
@[expose] def looseOrConflict (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (UB : ℕ) (I : Finset V) : Finset V :=
  I.filter (fun v ↦ UB < deltaMinusComp G k S v ∨ ∃ u ∈ I, G.Adj v u)

/-- Number of vertices in `I` that are loose (with respect to `UB`) or conflict in `I`. -/
noncomputable def looseOrConflictCount (G : SimpleGraph V) (k : ℕ) (S : Finset V) (UB : ℕ)
    (I : Finset V) : ℕ :=
  { v : V | IsLooseVertex G k S UB I v ∨ IsConflictVertex G I v }.ncard

/-- `looseOrConflict` cardinality equals `looseOrConflictCount`. -/
@[simp]
theorem looseOrConflict_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (UB : ℕ) (I : Finset V) :
    (looseOrConflict G k S UB I).card = looseOrConflictCount G k S UB I := by
  unfold looseOrConflict looseOrConflictCount IsLooseVertex IsConflictVertex
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, deltaMinusComp_eq_deltaMinus]
  tauto

/-- Membership characterization for `looseOrConflict`. -/
theorem mem_looseOrConflict_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (UB : ℕ) (I : Finset V) (v : V) :
    v ∈ looseOrConflict G k S UB I ↔
      IsLooseVertex G k S UB I v ∨ IsConflictVertex G I v := by
  simp only [looseOrConflict, Finset.mem_filter, IsLooseVertex, IsConflictVertex,
    deltaMinusComp_eq_deltaMinus]
  tauto

/-- An independent set has no conflict vertices. -/
theorem conflictVertices_eq_empty_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {I : Finset V} (hind : G.IsIndepSet (I : Set V)) :
    conflictVertices G I = ∅ := by
  ext v
  simp only [conflictVertices, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hv ⟨u, hu, hadj⟩
  exact hind hv hu (G.ne_of_adj hadj) hadj

/-- On an independent set, `looseOrConflict` coincides with `looseVertices`. -/
theorem looseOrConflict_eq_looseVertices_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {S I : Finset V} {UB : ℕ} (hind : G.IsIndepSet (I : Set V)) :
    looseOrConflict G k S UB I = looseVertices G k S UB I := by
  ext v
  simp only [looseOrConflict, looseVertices, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hloose | ⟨u, hu, hadj⟩⟩
    · exact ⟨hv, hloose⟩
    · exact absurd hadj (hind hv hu (G.ne_of_adj hadj))
  · rintro ⟨hv, hloose⟩
    exact ⟨hv, Or.inl hloose⟩

/-- The number of loose vertices with respect to `tisub G k S I` is at most `tisub G k S I`
(justifying `TryColor` line 5–6, `main.tex:475-476`). -/
theorem looseVertices_card_le_tisub (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S I : Finset V) :
    (looseVertices G k S (tisub G k S I) I).card ≤ tisub G k S I := by
  by_contra hgt
  push Not at hgt
  have hm : tisub G k S I + 1 ≤
      ((I : Set V) ∩ { v | tisub G k S I + 1 ≤ deltaMinus G k S v }).ncard := by
    have hEq : ((I : Set V) ∩ { v | tisub G k S I + 1 ≤ deltaMinus G k S v }).ncard =
        (looseVertices G k S (tisub G k S I) I).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, looseVertices,
        Finset.mem_filter, deltaMinusComp_eq_deltaMinus]
      constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by omega⟩
    rw [hEq]
    omega
  have hle := le_tisub_of_card_ge hm
  omega

/-- **Rule 1 condition** (`main.tex:376`): adding `v` to `I` leaves at most `UB` vertices in
`I ∪ {v}` that are loose (with respect to `UB`) or conflict in `I ∪ {v}`. -/
def Rule1Cond (G : SimpleGraph V) [DecidableEq V] (k : ℕ) (S : Finset V) (UB : ℕ)
    (I : Finset V) (v : V) : Prop :=
  looseOrConflictCount G k S UB (insert v I) ≤ UB

/-- Characterization of `Rule1Cond`. -/
theorem rule1Cond_iff (G : SimpleGraph V) [DecidableEq V] (k : ℕ) (S : Finset V) (UB : ℕ)
    (I : Finset V) (v : V) :
    Rule1Cond G k S UB I v ↔ looseOrConflictCount G k S UB (insert v I) ≤ UB := by
  rfl

/-- **Lemma 2 (general form)** (`lemma-R1`, `main.tex:379-392`):
any vertex set `I'` disjoint from `S` containing at most `UB` loose-or-conflict vertices
provides at most `UB` vertices for `S`. -/
theorem lemma_rule1_general {G : SimpleGraph V} {k : ℕ} {S I' : Finset V} {UB : ℕ}
    (hdisj : Disjoint S I') (hcard : looseOrConflictCount G k S UB I' ≤ UB) :
    IsUpperBoundFor G k S I' UB := by
  classical
  rw [isUpperBoundFor_iff_union hdisj]
  intro A hA hP
  by_cases hall : ∀ u ∈ A, u ∈ looseOrConflict G k S UB I'
  · have hsub : A ⊆ looseOrConflict G k S UB I' := fun u hu ↦ hall u hu
    calc
      A.card ≤ (looseOrConflict G k S UB I').card := Finset.card_le_card hsub
      _ = looseOrConflictCount G k S UB I' := looseOrConflict_card_eq G k S UB I'
      _ ≤ UB := hcard
  · push Not at hall
    rcases hall with ⟨u, huA, hunot⟩
    rw [mem_looseOrConflict_iff] at hunot
    push Not at hunot
    have huI' : u ∈ I' := hA huA
    have hnot_loose : deltaMinus G k S u ≤ UB := by
      have h := hunot.1
      unfold IsLooseVertex at h
      push Not at h
      exact h huI'
    have hnot_conflict : ∀ w ∈ I', ¬ G.Adj u w := by
      have h := hunot.2
      unfold IsConflictVertex at h
      push Not at h
      exact h huI'
    have hnoA : ∀ w ∈ A, ¬ G.Adj u w := fun w hw ↦ hnot_conflict w (hA hw)
    have hdelta : delta G A u = A.card := delta_eq_card_of_forall_not_adj hnoA
    have hle := isKPlex_union_delta_le_deltaMinus (hdisj.mono_right hA) hP
      (Finset.mem_union_right S huA)
    rw [hdelta] at hle
    exact le_trans hle hnot_loose

/-- **Lemma 2 (Rule 1)** (`lemma-R1`, `main.tex:379-384`):
after adding `v` to `I` according to Rule 1, `UB` is an upper bound on the number of vertices
that `I ∪ {v}` can provide for `S`. -/
theorem lemma_rule1 {G : SimpleGraph V} [DecidableEq V] {k : ℕ} {S I : Finset V} {UB : ℕ} {v : V}
    (hdisj : Disjoint S I) (hvS : v ∉ S) (hr1 : Rule1Cond G k S UB I v) :
    IsUpperBoundFor G k S (insert v I) UB :=
  lemma_rule1_general (Finset.disjoint_insert_right.mpr ⟨hvS, hdisj⟩) hr1

/-- Remark on Rule 1 (`main.tex:412`): starting from a maximal independent set `I₀` in `C`,
any extension `I' ⊆ C` satisfying Rule 1 adds at most `UB - 1` extra vertices to `I₀`. -/
theorem rule1_added_card_le {G : SimpleGraph V} [DecidableEq V] {k : ℕ} {S C I₀ I' : Finset V}
    {UB : ℕ} (hI₀I' : I₀ ⊆ I') (hI'C : I' ⊆ C)
    (hmax : ∀ v ∈ C, v ∉ I₀ → ∃ u ∈ I₀, G.Adj v u)
    (hcard : looseOrConflictCount G k S UB I' ≤ UB) :
    (I' \ I₀).card ≤ UB - 1 := by
  classical
  by_cases hempty : (I' \ I₀) = ∅
  · simp [hempty]
  · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hv₀' := Finset.mem_sdiff.mp hv₀
    obtain ⟨u₀, hu₀I₀, hadj₀⟩ := hmax v₀ (hI'C hv₀'.1) hv₀'.2
    have hsub : insert u₀ (I' \ I₀) ⊆ looseOrConflict G k S UB I' := by
      intro w hw
      rw [mem_looseOrConflict_iff]
      right
      rcases Finset.mem_insert.mp hw with rfl | hwdiff
      · exact ⟨hI₀I' hu₀I₀, v₀, hv₀'.1, hadj₀.symm⟩
      · have hw' := Finset.mem_sdiff.mp hwdiff
        obtain ⟨u, huI₀, hadj⟩ := hmax w (hI'C hw'.1) hw'.2
        exact ⟨hw'.1, u, hI₀I' huI₀, hadj⟩
    have hu₀_not : u₀ ∉ I' \ I₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hu₀I₀
    have hle : (I' \ I₀).card + 1 ≤ UB := by
      calc
        (I' \ I₀).card + 1 = (insert u₀ (I' \ I₀)).card :=
          (Finset.card_insert_of_notMem hu₀_not).symm
        _ ≤ (looseOrConflict G k S UB I').card := Finset.card_le_card hsub
        _ = looseOrConflictCount G k S UB I' := looseOrConflict_card_eq G k S UB I'
        _ ≤ UB := hcard
    omega

/-- **Rule 2 condition** (`main.tex:395`): `v` is adjacent to at most
`UB - deltaMinus G k S v` vertices in `I`, formulated without `ℕ`-truncation as
`|N(v) ∩ I| + δ_k^-(S, v) ≤ UB`. -/
def Rule2Cond (G : SimpleGraph V) (k : ℕ) (S : Finset V) (UB : ℕ) (I : Finset V) (v : V) :
    Prop :=
  ((I : Set V) ∩ G.neighborSet v).ncard + deltaMinus G k S v ≤ UB

/-- When `deltaMinus G k S v ≤ UB`, `Rule2Cond` is equivalent to the literal subtraction
inequality `|N(v) ∩ I| ≤ UB - deltaMinus G k S v` (`main.tex:395, 488`). -/
theorem rule2Cond_iff_sub {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S I : Finset V}
    {UB : ℕ} {v : V} (hle : deltaMinus G k S v ≤ UB) :
    Rule2Cond G k S UB I v ↔ (I.filter (G.Adj v)).card ≤ UB - deltaMinus G k S v := by
  unfold Rule2Cond
  have hEq : ((I : Set V) ∩ G.neighborSet v).ncard = (I.filter (G.Adj v)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborSet]
  rw [hEq]
  omega

/-- **Lemma 3 (Rule 2)** (`lemma-R2`, `main.tex:398-403`):
if `UB` is an upper bound for `I` and `v` satisfies Rule 2, then `UB` remains an upper bound
for `I ∪ {v}`. -/
theorem lemma_rule2 {G : SimpleGraph V} [DecidableEq V] {k : ℕ} {S I : Finset V} {UB : ℕ} {v : V}
    (hdisj : Disjoint S I) (hvS : v ∉ S)
    (hUB : IsUpperBoundFor G k S I UB) (hr2 : Rule2Cond G k S UB I v) :
    IsUpperBoundFor G k S (insert v I) UB := by
  classical
  have hdisj' : Disjoint S (insert v I) := Finset.disjoint_insert_right.mpr ⟨hvS, hdisj⟩
  rw [isUpperBoundFor_iff_union hdisj']
  intro A hA hP
  by_cases hvA : v ∈ A
  · have hsplit := card_eq_card_adj_add_delta G A v
    have hadj_sub : A.filter (G.Adj v) ⊆ I.filter (G.Adj v) := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hne : u ≠ v := (G.ne_of_adj hu'.2).symm
      have huI : u ∈ I := (Finset.mem_insert.mp (hA hu'.1)).resolve_left hne
      exact Finset.mem_filter.mpr ⟨huI, hu'.2⟩
    have hadj_le : (A.filter (G.Adj v)).card ≤ ((I : Set V) ∩ G.neighborSet v).ncard := by
      have hEq : ((I : Set V) ∩ G.neighborSet v).ncard = (I.filter (G.Adj v)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext u
        simp [SimpleGraph.mem_neighborSet]
      rw [hEq]
      exact Finset.card_le_card hadj_sub
    have hdelta_le : delta G A v ≤ deltaMinus G k S v :=
      isKPlex_union_delta_le_deltaMinus (hdisj'.mono_right hA) hP
        (Finset.mem_union_right S hvA)
    calc
      A.card = (A.filter (G.Adj v)).card + delta G A v := hsplit
      _ ≤ ((I : Set V) ∩ G.neighborSet v).ncard + deltaMinus G k S v :=
        Nat.add_le_add hadj_le hdelta_le
      _ ≤ UB := hr2
  · have hAI : A ⊆ I := by
      intro u hu
      exact (Finset.mem_insert.mp (hA hu)).resolve_left (fun h ↦ hvA (h ▸ hu))
    exact (isUpperBoundFor_iff_union hdisj).mp hUB A hAI hP

/-! ### Section 3.4: The TryColor and RelaxColoring Algorithms (Algorithms 1 & 2) -/

section Algorithms

variable [DecidableEq V]

/-- Greedy maximal independent set extraction (Lines 1–3 of Algorithm 2, `main.tex:470-473`). -/
@[expose] def greedyMaxIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (C : List V) :
    Finset V :=
  C.foldl (fun I v ↦ if ∀ u ∈ I, ¬ G.Adj v u then insert v I else I) ∅

private theorem greedyMaxIndepSet_foldl_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List V) (I₀ : Finset V) (hind₀ : G.IsIndepSet (I₀ : Set V)) :
    let I := L.foldl (fun I v ↦ if ∀ u ∈ I, ¬ G.Adj v u then insert v I else I) I₀
    I₀ ⊆ I ∧ I ⊆ I₀ ∪ L.toFinset ∧ G.IsIndepSet (I : Set V) ∧
      ∀ v ∈ L, v ∉ I → ∃ u ∈ I, G.Adj v u := by
  induction L generalizing I₀ with
  | nil =>
    simp [hind₀]
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hno
    · have hind1 : G.IsIndepSet ((insert x I₀ : Finset V) : Set V) := by
        intro u hu w hw hne hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hw
        rcases hu with rfl | hu
        · rcases hw with rfl | hw
          · exact hne rfl
          · exact hno w hw hadj
        · rcases hw with rfl | hw
          · exact hno u hu hadj.symm
          · exact hind₀ hu hw hne hadj
      obtain ⟨hsub1, hsub2, hind2, hmax2⟩ := ih (insert x I₀) hind1
      refine ⟨Finset.Subset.trans (Finset.subset_insert x I₀) hsub1, ?_, hind2, ?_⟩
      · refine Finset.Subset.trans hsub2 ?_
        intro v hv
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hv ⊢
        tauto
      · intro v hv hvnot
        rcases List.mem_cons.mp hv with rfl | hvxs
        · exact absurd (hsub1 (Finset.mem_insert_self v I₀)) hvnot
        · exact hmax2 v hvxs hvnot
    · push Not at hno
      obtain ⟨hsub1, hsub2, hind2, hmax2⟩ := ih I₀ hind₀
      refine ⟨hsub1, ?_, hind2, ?_⟩
      · refine Finset.Subset.trans hsub2 ?_
        intro v hv
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hv ⊢
        tauto
      · intro v hv hvnot
        rcases List.mem_cons.mp hv with rfl | hvxs
        · rcases hno with ⟨u, hu, hadj⟩
          exact ⟨u, hsub1 hu, hadj⟩
        · exact hmax2 v hvxs hvnot

/-- `greedyMaxIndepSet G C` is a subset of `C.toFinset`. -/
theorem greedyMaxIndepSet_subset (G : SimpleGraph V) [DecidableRel G.Adj] (C : List V) :
    greedyMaxIndepSet G C ⊆ C.toFinset := by
  have h := (greedyMaxIndepSet_foldl_inv G C ∅ (by simp)).2.1
  simpa [greedyMaxIndepSet] using h

/-- `greedyMaxIndepSet G C` is an independent set in `G`. -/
theorem greedyMaxIndepSet_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (C : List V) :
    G.IsIndepSet (greedyMaxIndepSet G C : Set V) :=
  (greedyMaxIndepSet_foldl_inv G C ∅ (by simp)).2.2.1

/-- `greedyMaxIndepSet G C` is maximal in `C`: every `v ∈ C` outside it has a neighbor in
it. -/
theorem greedyMaxIndepSet_maximal (G : SimpleGraph V) [DecidableRel G.Adj] (C : List V)
    {v : V} (hv : v ∈ C) (hvnot : v ∉ greedyMaxIndepSet G C) :
    ∃ u ∈ greedyMaxIndepSet G C, G.Adj v u :=
  (greedyMaxIndepSet_foldl_inv G C ∅ (by simp)).2.2.2 v hv hvnot

/-- If `C` is nonempty, `greedyMaxIndepSet G C` is nonempty (containing the head of `C`). -/
theorem greedyMaxIndepSet_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] {C : List V}
    (hC : C ≠ []) :
    (greedyMaxIndepSet G C).Nonempty := by
  cases C with
  | nil => exact absurd rfl hC
  | cons x xs =>
    have hsub := (greedyMaxIndepSet_foldl_inv G xs {x} (by simp)).1
    refine ⟨x, ?_⟩
    unfold greedyMaxIndepSet
    simp only [List.foldl_cons, Finset.notMem_empty, false_implies, implies_true, ↓reduceIte]
    exact hsub (Finset.mem_singleton_self x)

/-- Single-vertex Rule 1 update step (Lines 8–12 of Algorithm 2, `main.tex:478-484`). -/
@[expose] def tryColorRule1Step (G : SimpleGraph V) [DecidableRel G.Adj] (ub : ℕ)
    (st : Finset V × Finset V) (v : V) : Finset V × Finset V :=
  let I := st.1
  let LC := st.2
  if LC.card < ub ∧ v ∉ I then
    let CV := insert v ((I.filter (G.Adj v)) \ LC)
    if LC.card + CV.card ≤ ub then
      (insert v I, LC ∪ CV)
    else
      st
  else
    st

/-- Rule 1 phase of `TryColor` (Lines 6–12 of Algorithm 2, `main.tex:476-486`). -/
@[expose] def tryColorRule1 (G : SimpleGraph V) [DecidableRel G.Adj] (ub : ℕ)
    (C : List V) (I₀ LC₀ : Finset V) : Finset V × Finset V :=
  C.foldl (tryColorRule1Step G ub) (I₀, LC₀)

private theorem tryColorRule1_foldl_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (ub : ℕ) (L : List V) (I₀ LC₀ : Finset V)
    (hLC₀ : LC₀ = looseOrConflict G k S ub I₀) (hcard₀ : LC₀.card ≤ ub)
    (hmax₀ : ∀ v ∈ L, v ∉ I₀ → ∃ u ∈ I₀, G.Adj v u) :
    let res := L.foldl (tryColorRule1Step G ub) (I₀, LC₀)
    I₀ ⊆ res.1 ∧ res.1 ⊆ I₀ ∪ L.toFinset ∧
      res.2 = looseOrConflict G k S ub res.1 ∧ res.2.card ≤ ub := by
  induction L generalizing I₀ LC₀ with
  | nil =>
    exact ⟨Finset.Subset.refl I₀, Finset.subset_union_left, hLC₀, hcard₀⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons, tryColorRule1Step]
    split_ifs with hcond hfit
    · let CV := insert x ((I₀.filter (G.Adj x)) \ LC₀)
      have hLC_sub : LC₀ ⊆ I₀ := by
        rw [hLC₀]
        exact Finset.filter_subset _ I₀
      have hxLC : x ∉ LC₀ := fun h ↦ hcond.2 (hLC_sub h)
      have hdisjCV : Disjoint LC₀ CV := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hxLC, Finset.disjoint_sdiff⟩
      have hcard1 : (LC₀ ∪ CV).card ≤ ub := by
        rw [Finset.card_union_of_disjoint hdisjCV]
        exact hfit
      have hx_nbr : ∃ u ∈ I₀, G.Adj x u := hmax₀ x (List.mem_cons_self ..) hcond.2
      have hLC1 : LC₀ ∪ CV = looseOrConflict G k S ub (insert x I₀) := by
        ext u
        simp only [Finset.mem_union, CV, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_filter, looseOrConflict]
        rw [hLC₀]
        simp only [looseOrConflict, Finset.mem_filter]
        constructor
        · rintro (⟨huI, hprop⟩ | rfl | ⟨⟨huI, hadj⟩, _⟩)
          · refine ⟨Or.inr huI, ?_⟩
            rcases hprop with hloose | ⟨w, hwI, hadjw⟩
            · exact Or.inl hloose
            · exact Or.inr ⟨w, Or.inr hwI, hadjw⟩
          · rcases hx_nbr with ⟨w, hwI, hadjw⟩
            exact ⟨Or.inl rfl, Or.inr ⟨w, Or.inr hwI, hadjw⟩⟩
          · exact ⟨Or.inr huI, Or.inr ⟨x, Or.inl rfl, hadj.symm⟩⟩
        · rintro ⟨rfl | huI, hloose | ⟨w, rfl | hwI, hadjw⟩⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨huI, Or.inl hloose⟩
          · by_cases huLC : u ∈ I₀ ∧ (ub < deltaMinusComp G k S u ∨ ∃ y ∈ I₀, G.Adj u y)
            · exact Or.inl huLC
            · exact Or.inr (Or.inr ⟨⟨huI, hadjw.symm⟩, huLC⟩)
          · exact Or.inl ⟨huI, Or.inr ⟨w, hwI, hadjw⟩⟩
      have hmax1 : ∀ v ∈ xs, v ∉ insert x I₀ → ∃ u ∈ insert x I₀, G.Adj v u := by
        intro v hv hvnot
        have hvnot0 : v ∉ I₀ := fun h ↦ hvnot (Finset.mem_insert_of_mem h)
        obtain ⟨u, huI, hadj⟩ := hmax₀ v (List.mem_cons_of_mem x hv) hvnot0
        exact ⟨u, Finset.mem_insert_of_mem huI, hadj⟩
      obtain ⟨hsub1, hsub2, hLC2, hcard2⟩ := ih (insert x I₀) (LC₀ ∪ CV) hLC1 hcard1 hmax1
      refine ⟨Finset.Subset.trans (Finset.subset_insert x I₀) hsub1, ?_, hLC2, hcard2⟩
      refine Finset.Subset.trans hsub2 ?_
      intro v hv
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hv ⊢
      tauto
    · have hmax1 : ∀ v ∈ xs, v ∉ I₀ → ∃ u ∈ I₀, G.Adj v u :=
        fun v hv ↦ hmax₀ v (List.mem_cons_of_mem x hv)
      obtain ⟨hsub1, hsub2, hLC2, hcard2⟩ := ih I₀ LC₀ hLC₀ hcard₀ hmax1
      refine ⟨hsub1, ?_, hLC2, hcard2⟩
      refine Finset.Subset.trans hsub2 ?_
      intro v hv
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hv ⊢
      tauto
    · have hmax1 : ∀ v ∈ xs, v ∉ I₀ → ∃ u ∈ I₀, G.Adj v u :=
        fun v hv ↦ hmax₀ v (List.mem_cons_of_mem x hv)
      obtain ⟨hsub1, hsub2, hLC2, hcard2⟩ := ih I₀ LC₀ hLC₀ hcard₀ hmax1
      refine ⟨hsub1, ?_, hLC2, hcard2⟩
      refine Finset.Subset.trans hsub2 ?_
      intro v hv
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hv ⊢
      tauto

/-- Single-vertex Rule 2 update step (Lines 13–15 of Algorithm 2, `main.tex:487-489`). -/
@[expose] def tryColorRule2Step (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (ub : ℕ) (I : Finset V) (v : V) : Finset V :=
  if v ∉ I ∧ deltaMinusComp G k S v < ub ∧
      (I.filter (G.Adj v)).card ≤ ub - deltaMinusComp G k S v then
    insert v I
  else
    I

/-- Rule 2 phase of `TryColor` (Lines 13–15 of Algorithm 2, `main.tex:487-489`). -/
@[expose] def tryColorRule2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (ub : ℕ) (C : List V) (I₁ : Finset V) : Finset V :=
  C.foldl (tryColorRule2Step G k S ub) I₁

private theorem tryColorRule2_foldl_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (ub : ℕ) (L : List V) (I₁ : Finset V)
    (hdisjI : Disjoint S I₁) (hdisjL : Disjoint S L.toFinset)
    (hUB₁ : IsUpperBoundFor G k S I₁ ub) :
    let I₂ := L.foldl (tryColorRule2Step G k S ub) I₁
    I₁ ⊆ I₂ ∧ I₂ ⊆ I₁ ∪ L.toFinset ∧ IsUpperBoundFor G k S I₂ ub := by
  induction L generalizing I₁ with
  | nil =>
    simp [hUB₁]
  | cons x xs ih =>
    dsimp only [List.foldl_cons, tryColorRule2Step]
    have hxS : x ∉ S :=
      Finset.disjoint_right.mp hdisjL (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hdisj_xs : Disjoint S xs.toFinset :=
      hdisjL.mono_right (by intro v hv; simp [List.mem_toFinset.mp hv])
    split_ifs with hcond
    · have hle : deltaMinus G k S x ≤ ub := by
        rw [← deltaMinusComp_eq_deltaMinus]
        exact le_of_lt hcond.2.1
      have hr2 : Rule2Cond G k S ub I₁ x := by
        rw [rule2Cond_iff_sub hle]
        simpa only [deltaMinusComp_eq_deltaMinus] using hcond.2.2
      have hUB' : IsUpperBoundFor G k S (insert x I₁) ub :=
        lemma_rule2 hdisjI hxS hUB₁ hr2
      have hdisj' : Disjoint S (insert x I₁) := Finset.disjoint_insert_right.mpr ⟨hxS, hdisjI⟩
      obtain ⟨hsub1, hsub2, hUB2⟩ := ih (insert x I₁) hdisj' hdisj_xs hUB'
      refine ⟨Finset.Subset.trans (Finset.subset_insert x I₁) hsub1, ?_, hUB2⟩
      refine Finset.Subset.trans hsub2 ?_
      intro v hv
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hv ⊢
      tauto
    · obtain ⟨hsub1, hsub2, hUB2⟩ := ih I₁ hdisjI hdisj_xs hUB₁
      refine ⟨hsub1, ?_, hUB2⟩
      refine Finset.Subset.trans hsub2 ?_
      intro v hv
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hv ⊢
      tauto

/-- **Algorithm 2: `TryColor(G, k, S, C)`** (`alg-TryColor`, `main.tex:463-491`):
extracts a greedy maximal independent set `I₀ ⊆ C`, computes `ub = TISUB(I₀, S)`,
relaxes `I₀` via Rule 1, and further relaxes via Rule 2, returning `(I, ub)`. -/
@[expose] def tryColor (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) : Finset V × ℕ :=
  let I₀ := greedyMaxIndepSet G C
  let ub := tisubComp G k S I₀
  let LC₀ := looseVertices G k S ub I₀
  let I₁ := (tryColorRule1 G ub C I₀ LC₀).1
  let I₂ := tryColorRule2 G k S ub C I₁
  (I₂, ub)

/-- Stagewise equation lemma for `tryColor`. -/
theorem tryColor_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) :
    tryColor G k S C =
      let I₀ := greedyMaxIndepSet G C
      let ub := tisubComp G k S I₀
      let LC₀ := looseVertices G k S ub I₀
      let I₁ := (tryColorRule1 G ub C I₀ LC₀).1
      (tryColorRule2 G k S ub C I₁, ub) := by
  rfl

private theorem tryColor_subset_and_contains_greedy (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : List V) :
    greedyMaxIndepSet G C ⊆ (tryColor G k S C).1 ∧ (tryColor G k S C).1 ⊆ C.toFinset := by
  let I₀ := greedyMaxIndepSet G C
  let ub := tisubComp G k S I₀
  let LC₀ := looseVertices G k S ub I₀
  have hind₀ : G.IsIndepSet (I₀ : Set V) := greedyMaxIndepSet_isIndepSet G C
  have hI₀_sub : I₀ ⊆ C.toFinset := greedyMaxIndepSet_subset G C
  have hLC₀ : LC₀ = looseOrConflict G k S ub I₀ :=
    (looseOrConflict_eq_looseVertices_of_isIndepSet hind₀).symm
  have hcard₀ : LC₀.card ≤ ub := by
    simp only [LC₀, ub, tisubComp_eq_tisub]
    exact looseVertices_card_le_tisub G k S I₀
  have hr1 := tryColorRule1_foldl_inv G k S ub C I₀ LC₀ hLC₀ hcard₀
    (fun v hv ↦ greedyMaxIndepSet_maximal G C hv)
  have hI₁_sub : (tryColorRule1 G ub C I₀ LC₀).1 ⊆ C.toFinset :=
    Finset.Subset.trans hr1.2.1 (Finset.union_subset hI₀_sub (Finset.Subset.refl _))
  have hr2_bounds : ∀ (L : List V) (A : Finset V),
      A ⊆ L.foldl (tryColorRule2Step G k S ub) A ∧
        L.foldl (tryColorRule2Step G k S ub) A ⊆ A ∪ L.toFinset := by
    intro L
    induction L with
    | nil => intro A; simp
    | cons x xs ih =>
      intro A
      dsimp only [List.foldl_cons, tryColorRule2Step]
      split_ifs
      · obtain ⟨h1, h2⟩ := ih (insert x A)
        refine ⟨Finset.Subset.trans (Finset.subset_insert x A) h1,
          Finset.Subset.trans h2 ?_⟩
        intro v hv
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hv ⊢
        tauto
      · obtain ⟨h1, h2⟩ := ih A
        refine ⟨h1, Finset.Subset.trans h2 ?_⟩
        intro v hv
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hv ⊢
        tauto
  obtain ⟨h2a, h2b⟩ := hr2_bounds C (tryColorRule1 G ub C I₀ LC₀).1
  constructor
  · exact Finset.Subset.trans hr1.1 h2a
  · exact Finset.Subset.trans h2b (Finset.union_subset hI₁_sub (Finset.Subset.refl _))

/-- The vertex set returned by `tryColor` is a subset of `C.toFinset`. -/
theorem tryColor_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : List V) :
    (tryColor G k S C).1 ⊆ C.toFinset :=
  (tryColor_subset_and_contains_greedy G k S C).2

/-- When `C` is nonempty, `tryColor` returns a nonempty subset of `C.toFinset`. -/
theorem tryColor_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) {C : List V} (hC : C ≠ []) :
    (tryColor G k S C).1.Nonempty :=
  (greedyMaxIndepSet_nonempty G hC).mono (tryColor_subset_and_contains_greedy G k S C).1

/-- The upper bound returned by `tryColor` never exceeds `min |I| k`. -/
theorem tryColor_ub_le_gcb (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : List V) :
    (tryColor G k S C).2 ≤ min (tryColor G k S C).1.card k := by
  have hsub := (tryColor_subset_and_contains_greedy G k S C).1
  have htisub : (tryColor G k S C).2 = tisub G k S (greedyMaxIndepSet G C) := by
    simp [tryColor]
  rw [htisub]
  exact le_trans (tisub_le_gcb G k S (greedyMaxIndepSet G C))
    (min_le_min_right k (Finset.card_le_card hsub))

/-- **Soundness of Algorithm 2 (`TryColor`)** (`alg-TryColor`, `main.tex:463-491`):
if `S` and `C` are disjoint, the returned `ub` is a valid upper bound on the number of
vertices that the returned set `I` can provide for `S`. -/
theorem tryColor_sound (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {S : Finset V} {C : List V} (hdisj : Disjoint S C.toFinset) :
    IsUpperBoundFor G k S (tryColor G k S C).1 (tryColor G k S C).2 := by
  let I₀ := greedyMaxIndepSet G C
  let ub := tisubComp G k S I₀
  let LC₀ := looseVertices G k S ub I₀
  have hind₀ : G.IsIndepSet (I₀ : Set V) := greedyMaxIndepSet_isIndepSet G C
  have hI₀_sub : I₀ ⊆ C.toFinset := greedyMaxIndepSet_subset G C
  have hLC₀ : LC₀ = looseOrConflict G k S ub I₀ :=
    (looseOrConflict_eq_looseVertices_of_isIndepSet hind₀).symm
  have hcard₀ : LC₀.card ≤ ub := by
    simp only [LC₀, ub, tisubComp_eq_tisub]
    exact looseVertices_card_le_tisub G k S I₀
  have hr1 := tryColorRule1_foldl_inv G k S ub C I₀ LC₀ hLC₀ hcard₀
    (fun v hv ↦ greedyMaxIndepSet_maximal G C hv)
  have hI₁_sub : (tryColorRule1 G ub C I₀ LC₀).1 ⊆ C.toFinset :=
    Finset.Subset.trans hr1.2.1 (Finset.union_subset hI₀_sub (Finset.Subset.refl _))
  have hdisj₁ : Disjoint S (tryColorRule1 G ub C I₀ LC₀).1 := hdisj.mono_right hI₁_sub
  have hcount₁ : looseOrConflictCount G k S ub (tryColorRule1 G ub C I₀ LC₀).1 ≤ ub := by
    rw [← looseOrConflict_card_eq]
    dsimp only [tryColorRule1]
    rw [← hr1.2.2.1]
    exact hr1.2.2.2
  have hUB₁ : IsUpperBoundFor G k S (tryColorRule1 G ub C I₀ LC₀).1 ub :=
    lemma_rule1_general hdisj₁ hcount₁
  have hr2 := tryColorRule2_foldl_inv G k S ub C (tryColorRule1 G ub C I₀ LC₀).1
    hdisj₁ hdisj hUB₁
  exact hr2.2.2

/-- Strictly decreasing length helper for filtering out a nonempty subset of `C`. -/
theorem filter_notMem_length_lt {C : List V} {I : Finset V}
    (hsub : I ⊆ C.toFinset) (hne : I.Nonempty) :
    (C.filter (fun v ↦ decide (v ∉ I))).length < C.length := by
  obtain ⟨x, hxI⟩ := hne
  have hxC : x ∈ C := List.mem_toFinset.mp (hsub hxI)
  refine List.length_filter_lt_length_iff_exists.mpr ⟨x, hxC, ?_⟩
  simp [hxI]

/-- Candidate-side upper bound accumulator for Algorithm 1 (`RelaxColoring`). -/
def relaxColoringAux (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) : ℕ :=
  match C with
  | [] => 0
  | x :: xs =>
    let res := tryColor G k S (x :: xs)
    let C' := (x :: xs).filter (fun v ↦ decide (v ∉ res.1))
    res.2 + relaxColoringAux G k S C'
termination_by C.length
decreasing_by
  exact filter_notMem_length_lt (tryColor_subset G k S (x :: xs))
    (tryColor_nonempty G k S (List.cons_ne_nil x xs))

/-- **Algorithm 1: `RelaxColoring(G, k, S, C)`** (`alg-RelaxColoring`, `main.tex:447-460`):
computes the RelaxGCB upper bound $|S| + \sum ub$ by iteratively invoking `TryColor`. -/
def relaxColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) : ℕ :=
  S.card + relaxColoringAux G k S C

/-- Equation lemma for `relaxColoring`. -/
theorem relaxColoring_eq_card_add (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset V) (C : List V) :
    relaxColoring G k S C = S.card + relaxColoringAux G k S C := by
  rfl

/-- `relaxColoringAux` on the empty candidate list is `0`. -/
@[simp]
theorem relaxColoringAux_nil (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    relaxColoringAux G k S [] = 0 := by
  unfold relaxColoringAux
  rfl

/-- Unrolling equation for `relaxColoringAux` on a nonempty candidate list. -/
theorem relaxColoringAux_cons (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (x : V) (xs : List V) :
    relaxColoringAux G k S (x :: xs) =
      (tryColor G k S (x :: xs)).2 +
        relaxColoringAux G k S
          ((x :: xs).filter (fun v ↦ decide (v ∉ (tryColor G k S (x :: xs)).1))) := by
  conv_lhs => unfold relaxColoringAux

/-- `relaxColoringAux` yields a valid upper bound on the number of vertices `C` can provide
for `S`. -/
theorem relaxColoringAux_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) (hdisj : Disjoint S C.toFinset) :
    IsUpperBoundFor G k S C.toFinset (relaxColoringAux G k S C) := by
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    cases C with
    | nil =>
      simp
    | cons x xs =>
      unfold relaxColoringAux
      dsimp only
      let L := x :: xs
      let res := tryColor G k S L
      let C' := L.filter (fun v ↦ decide (v ∉ res.1))
      have hlt : C'.length < n := by
        rw [← hn]
        exact filter_notMem_length_lt (tryColor_subset G k S L)
          (tryColor_nonempty G k S (List.cons_ne_nil x xs))
      have hC'_sub : C'.toFinset ⊆ L.toFinset := by
        intro v hv
        simp only [C', List.mem_toFinset, List.mem_filter] at hv ⊢
        exact hv.1
      have hUB_res : IsUpperBoundFor G k S res.1 res.2 := tryColor_sound G k hdisj
      have hUB_rest : IsUpperBoundFor G k S C'.toFinset (relaxColoringAux G k S C') :=
        ih C'.length hlt C' (hdisj.mono_right hC'_sub) rfl
      have hcov : L.toFinset ⊆ res.1 ∪ C'.toFinset := by
        intro v hv
        by_cases hvI : v ∈ res.1
        · exact Finset.mem_union_left _ hvI
        · refine Finset.mem_union_right _ ?_
          simp only [C', List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨List.mem_toFinset.mp hv, hvI⟩
      exact isUpperBoundFor_subset (isUpperBoundFor_union hUB_res hUB_rest) hcov

/-- **Soundness of Algorithm 1 (`RelaxColoring` / RelaxGCB)** (`alg-RelaxColoring`,
`main.tex:447-460`): every $k$-plex `P` extending `S` inside `S ∪ C` has size at most
`relaxColoring G k S C`. -/
theorem relaxColoring_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S : Finset V} {C : List V} (hdisj : Disjoint S C.toFinset)
    {P : Finset V} (hSP : S ⊆ P) (hcov : ∀ v ∈ P, v ∈ S ∨ v ∈ C) (hP : IsKPlex G k P) :
    P.card ≤ relaxColoring G k S C := by
  have hcov' : ∀ v ∈ P, v ∈ S ∨ v ∈ C.toFinset := by
    intro v hv
    exact (hcov v hv).imp_right List.mem_toFinset.mpr
  exact (relaxColoringAux_sound G k S C hdisj).card_le hSP hcov' hP

/-- For any valid candidate set `C`, `omegaK G k S ≤ relaxColoring G k S C`. -/
theorem omegaK_le_relaxColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S : Finset V} {C : List V} (hC : IsValidCandidateSet G k S C.toFinset) :
    omegaK G k S ≤ relaxColoring G k S C :=
  omegaK_le_of_isUpperBoundFor hC (relaxColoringAux_sound G k S C hC.disjoint)

/-! ### Baseline Greedy GCB and Greedy TISUB Algorithms (for Section 3.3 / 4.2 Comparisons) -/

/-- Baseline greedy GCB candidate bound: iteratively extracts a greedy maximal independent
set `I` and accumulates `min |I| k` (`main.tex:194, 433`). -/
def greedyGCBAux (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (C : List V) : ℕ :=
  match C with
  | [] => 0
  | x :: xs =>
    let I := greedyMaxIndepSet G (x :: xs)
    let C' := (x :: xs).filter (fun v ↦ decide (v ∉ I))
    min I.card k + greedyGCBAux G k C'
termination_by C.length
decreasing_by
  exact filter_notMem_length_lt (greedyMaxIndepSet_subset G (x :: xs))
    (greedyMaxIndepSet_nonempty G (List.cons_ne_nil x xs))

/-- Baseline greedy GCB upper bound $|S| + \sum \min\{|I_i|, k\}$ (`main.tex:314, 433`). -/
def greedyGCB (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) (C : List V) : ℕ :=
  S.card + greedyGCBAux G k C

/-- Equation lemma for `greedyGCB`. -/
theorem greedyGCB_eq_card_add (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset V) (C : List V) :
    greedyGCB G k S C = S.card + greedyGCBAux G k C := by
  rfl

/-- `greedyGCBAux` on the empty candidate list is `0`. -/
@[simp]
theorem greedyGCBAux_nil (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    greedyGCBAux G k [] = 0 := by
  unfold greedyGCBAux
  rfl

/-- Unrolling equation for `greedyGCBAux` on a nonempty candidate list. -/
theorem greedyGCBAux_cons (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (x : V) (xs : List V) :
    greedyGCBAux G k (x :: xs) =
      min (greedyMaxIndepSet G (x :: xs)).card k +
        greedyGCBAux G k
          ((x :: xs).filter (fun v ↦ decide (v ∉ greedyMaxIndepSet G (x :: xs)))) := by
  conv_lhs => unfold greedyGCBAux

/-- Greedy TISUB candidate bound (without Rules 1 and 2): iteratively extracts a greedy maximal
independent set `I` and accumulates `TISUB(I, S)` (`main.tex:433, 726`). -/
def greedyTISUBAux (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) : ℕ :=
  match C with
  | [] => 0
  | x :: xs =>
    let I := greedyMaxIndepSet G (x :: xs)
    let C' := (x :: xs).filter (fun v ↦ decide (v ∉ I))
    tisubComp G k S I + greedyTISUBAux G k S C'
termination_by C.length
decreasing_by
  exact filter_notMem_length_lt (greedyMaxIndepSet_subset G (x :: xs))
    (greedyMaxIndepSet_nonempty G (List.cons_ne_nil x xs))

/-- Greedy TISUB upper bound $|S| + \sum \mathrm{TISUB}(I_i, S)$ (`main.tex:433, 726`). -/
def greedyTISUB (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) : ℕ :=
  S.card + greedyTISUBAux G k S C

/-- Equation lemma for `greedyTISUB`. -/
theorem greedyTISUB_eq_card_add (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset V) (C : List V) :
    greedyTISUB G k S C = S.card + greedyTISUBAux G k S C := by
  rfl

/-- `greedyTISUBAux` on the empty candidate list is `0`. -/
@[simp]
theorem greedyTISUBAux_nil (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    greedyTISUBAux G k S [] = 0 := by
  unfold greedyTISUBAux
  rfl

/-- Unrolling equation for `greedyTISUBAux` on a nonempty candidate list. -/
theorem greedyTISUBAux_cons (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (x : V) (xs : List V) :
    greedyTISUBAux G k S (x :: xs) =
      tisubComp G k S (greedyMaxIndepSet G (x :: xs)) +
        greedyTISUBAux G k S
          ((x :: xs).filter (fun v ↦ decide (v ∉ greedyMaxIndepSet G (x :: xs)))) := by
  conv_lhs => unfold greedyTISUBAux

/-- Greedy TISUB never exceeds greedy GCB (`main.tex:346, 433`). -/
theorem greedyTISUB_le_greedyGCB (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset V) (C : List V) :
    greedyTISUB G k S C ≤ greedyGCB G k S C := by
  unfold greedyTISUB greedyGCB
  refine Nat.add_le_add_left ?_ S.card
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    cases C with
    | nil =>
      simp
    | cons x xs =>
      unfold greedyTISUBAux greedyGCBAux
      dsimp only
      let L := x :: xs
      let I := greedyMaxIndepSet G L
      let C' := L.filter (fun v ↦ decide (v ∉ I))
      have hlt : C'.length < n := by
        rw [← hn]
        exact filter_notMem_length_lt (greedyMaxIndepSet_subset G L)
          (greedyMaxIndepSet_nonempty G (List.cons_ne_nil x xs))
      have h1 : tisubComp G k S I ≤ min I.card k := by
        rw [tisubComp_eq_tisub]
        exact tisub_le_gcb G k S I
      exact Nat.add_le_add h1 (ih C'.length hlt C' rfl)

/-- Soundness of `greedyTISUB`. -/
theorem greedyTISUBAux_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) (hdisj : Disjoint S C.toFinset) :
    IsUpperBoundFor G k S C.toFinset (greedyTISUBAux G k S C) := by
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    cases C with
    | nil =>
      simp
    | cons x xs =>
      unfold greedyTISUBAux
      dsimp only
      let L := x :: xs
      let I := greedyMaxIndepSet G L
      let C' := L.filter (fun v ↦ decide (v ∉ I))
      have hI_sub : I ⊆ L.toFinset := greedyMaxIndepSet_subset G L
      have hlt : C'.length < n := by
        rw [← hn]
        exact filter_notMem_length_lt hI_sub (greedyMaxIndepSet_nonempty G (List.cons_ne_nil x xs))
      have hC'_sub : C'.toFinset ⊆ L.toFinset := by
        intro v hv
        simp only [C', List.mem_toFinset, List.mem_filter] at hv ⊢
        exact hv.1
      have hUB_I : IsUpperBoundFor G k S I (tisubComp G k S I) := by
        rw [tisubComp_eq_tisub]
        exact lemma_tisub (hdisj.mono_right hI_sub) (greedyMaxIndepSet_isIndepSet G L)
      have hUB_rest : IsUpperBoundFor G k S C'.toFinset (greedyTISUBAux G k S C') :=
        ih C'.length hlt C' (hdisj.mono_right hC'_sub) rfl
      have hcov : L.toFinset ⊆ I ∪ C'.toFinset := by
        intro v hv
        by_cases hvI : v ∈ I
        · exact Finset.mem_union_left _ hvI
        · refine Finset.mem_union_right _ ?_
          simp only [C', List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨List.mem_toFinset.mp hv, hvI⟩
      exact isUpperBoundFor_subset (isUpperBoundFor_union hUB_I hUB_rest) hcov

/-- Soundness of `greedyGCB`. -/
theorem greedyGCBAux_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : List V) (hdisj : Disjoint S C.toFinset) :
    IsUpperBoundFor G k S C.toFinset (greedyGCBAux G k C) := by
  have hle : greedyTISUBAux G k S C ≤ greedyGCBAux G k C := by
    have h := greedyTISUB_le_greedyGCB G k S C
    unfold greedyTISUB greedyGCB at h
    omega
  exact isUpperBoundFor_mono_ub (greedyTISUBAux_sound G k S C hdisj) hle

/-! ### Exact Operation-Count Complexity Bounds (`main.tex:497`) -/

/-- Exact count of neighborhood-intersection operations executed by `TryColor(G, k, S, C)`
across its three passes (Lines 3, 8, and 14 of Algorithm 2, `main.tex:497`). -/
def tryColorIntersectOps (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : List V) : ℕ :=
  let I₀ := greedyMaxIndepSet G C
  let ub := tisubComp G k S I₀
  let LC₀ := looseVertices G k S ub I₀
  let r1Ops := (C.foldl (fun (st : Finset V × Finset V × ℕ) v ↦
    let I := st.1
    let LC := st.2.1
    let ops := st.2.2
    if LC.card < ub ∧ v ∉ I then
      let CV := insert v ((I.filter (G.Adj v)) \ LC)
      if LC.card + CV.card ≤ ub then
        (insert v I, LC ∪ CV, ops + 1)
      else
        (I, LC, ops + 1)
    else
      st) (I₀, LC₀, 0)).2.2
  let I₁ := (tryColorRule1 G ub C I₀ LC₀).1
  let r2Ops := (C.foldl (fun (st : Finset V × ℕ) v ↦
    let I := st.1
    let ops := st.2
    if v ∉ I ∧ deltaMinusComp G k S v < ub then
      if (I.filter (G.Adj v)).card ≤ ub - deltaMinusComp G k S v then
        (insert v I, ops + 1)
      else
        (I, ops + 1)
    else
      st) (I₁, 0)).2
  C.length + r1Ops + r2Ops

/-- Exact count of neighborhood-intersection operations executed by
`RelaxColoring(G, k, S, C)` (`main.tex:497`). -/
def relaxColoringIntersectOps (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : List V) : ℕ :=
  match C with
  | [] => 0
  | x :: xs =>
    let res := tryColor G k S (x :: xs)
    let C' := (x :: xs).filter (fun v ↦ decide (v ∉ res.1))
    tryColorIntersectOps G k S (x :: xs) + relaxColoringIntersectOps G k S C'
termination_by C.length
decreasing_by
  exact filter_notMem_length_lt (tryColor_subset G k S (x :: xs))
    (tryColor_nonempty G k S (List.cons_ne_nil x xs))

private theorem foldl_r1Ops_le (G : SimpleGraph V) [DecidableRel G.Adj] (ub : ℕ)
    (L : List V) (I LC : Finset V) (acc : ℕ) :
    (L.foldl (fun (st : Finset V × Finset V × ℕ) v ↦
      let I := st.1
      let LC := st.2.1
      let ops := st.2.2
      if LC.card < ub ∧ v ∉ I then
        let CV := insert v ((I.filter (G.Adj v)) \ LC)
        if LC.card + CV.card ≤ ub then
          (insert v I, LC ∪ CV, ops + 1)
        else
          (I, LC, ops + 1)
      else
        st) (I, LC, acc)).2.2 ≤ acc + L.length := by
  induction L generalizing I LC acc with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl_cons, List.length_cons]
    split_ifs
    · exact le_trans (ih _ _ _) (by omega)
    · exact le_trans (ih _ _ _) (by omega)
    · exact le_trans (ih _ _ _) (by omega)

private theorem foldl_r2Ops_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (ub : ℕ) (L : List V) (I : Finset V) (acc : ℕ) :
    (L.foldl (fun (st : Finset V × ℕ) v ↦
      let I := st.1
      let ops := st.2
      if v ∉ I ∧ deltaMinusComp G k S v < ub then
        if (I.filter (G.Adj v)).card ≤ ub - deltaMinusComp G k S v then
          (insert v I, ops + 1)
        else
          (I, ops + 1)
      else
        st) (I, acc)).2 ≤ acc + L.length := by
  induction L generalizing I acc with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl_cons, List.length_cons]
    split_ifs
    · exact le_trans (ih _ _) (by omega)
    · exact le_trans (ih _ _) (by omega)
    · exact le_trans (ih _ _) (by omega)

/-- **Time-complexity operation bound for `TryColor`** (`main.tex:497`):
`TryColor` executes at most `3 * |C|` neighborhood-intersection operations, yielding
$O(|C| \cdot T)$ time when each intersection takes time $O(T)$. -/
theorem tryColorIntersectOps_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : List V) :
    tryColorIntersectOps G k S C ≤ 3 * C.length := by
  unfold tryColorIntersectOps
  dsimp only
  have h1 := foldl_r1Ops_le G (tisubComp G k S (greedyMaxIndepSet G C)) C
    (greedyMaxIndepSet G C)
    (looseVertices G k S (tisubComp G k S (greedyMaxIndepSet G C)) (greedyMaxIndepSet G C)) 0
  have h2 := foldl_r2Ops_le G k S (tisubComp G k S (greedyMaxIndepSet G C)) C
    (tryColorRule1 G (tisubComp G k S (greedyMaxIndepSet G C)) C (greedyMaxIndepSet G C)
      (looseVertices G k S (tisubComp G k S (greedyMaxIndepSet G C)) (greedyMaxIndepSet G C))).1 0
  dsimp only at h1 h2
  omega

/-- **Time-complexity operation bound for `RelaxColoring`** (`main.tex:497`):
`RelaxColoring` executes at most `3 * |C|^2` neighborhood-intersection operations, yielding
$O(|C|^2 \cdot T)$ time when each intersection takes time $O(T)$. -/
theorem relaxColoringIntersectOps_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : List V) :
    relaxColoringIntersectOps G k S C ≤ 3 * C.length * C.length := by
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    cases C with
    | nil =>
      simp [relaxColoringIntersectOps]
    | cons x xs =>
      unfold relaxColoringIntersectOps
      dsimp only
      let L := x :: xs
      let res := tryColor G k S L
      let C' := L.filter (fun v ↦ decide (v ∉ res.1))
      have hlt : C'.length < n := by
        rw [← hn]
        exact filter_notMem_length_lt (tryColor_subset G k S L)
          (tryColor_nonempty G k S (List.cons_ne_nil x xs))
      have h1 : tryColorIntersectOps G k S L ≤ 3 * n := by
        rw [← hn]
        exact tryColorIntersectOps_le G k S L
      have h2 : relaxColoringIntersectOps G k S C' ≤ 3 * C'.length * C'.length :=
        ih C'.length hlt C' rfl
      have h3 : 3 * C'.length * C'.length ≤ 3 * (n - 1) * n := by
        have hle1 : C'.length ≤ n - 1 := by omega
        have hle2 : C'.length ≤ n := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hle1) hle2
      have hpos : 1 ≤ n := by omega
      have hmul : 3 * n + 3 * (n - 1) * n = 3 * n * n := by
        calc
          3 * n + 3 * (n - 1) * n = 3 * 1 * n + 3 * (n - 1) * n := by simp
          _ = 3 * (1 + (n - 1)) * n := by rw [Nat.mul_add, Nat.add_mul]
          _ = 3 * n * n := by rw [Nat.add_sub_of_le hpos]
      change tryColorIntersectOps G k S L + relaxColoringIntersectOps G k S C' ≤ 3 * n * n
      omega

end Algorithms

end Papers.arxiv_2301_07300

end
