module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
public import Papers.arxiv_2309_15196.MetricProperties

/-!
# Sierpiński Metric Dimension of Paths and Degree-Deficit Lower Bound for Trees

This module formalizes Proposition 2.4 and Lemma 2.5 of Section 2 of
Henning, Klavžar, and Yero (`arXiv:2309.15196v1`) under standard Lean axioms:

1. **Sierpiński metric dimension of paths (Proposition 2.4)**: the $(P_1, P_1)$ boundary value
   `sierpinskiMetricDim_pathGraph_one_one` ($\dim_{\mathrm{S}}(P_1, P_1) = 0$), the exact formula
   `sierpinskiMetricDim_pathGraph` ($\dim_{\mathrm{S}}(P_n, P_m) = 1$ whenever $n, m \ge 1$ and
   $nm \ge 2$), and its isomorphism-invariant tree corollary `sierpinskiMetricDim_of_iso_pathGraph`.
2. **Degree-deficit lower bound for Sierpiński products of trees (Lemma 2.5)**:
   `sum_max_metricDim_sub_degree_le_metricDim_sierpinskiProd` and
   `sum_max_metricDim_sub_degree_le_sierpinskiMetricDim`
   ($\dim_{\mathrm{S}}(T_1, T_2) \ge \sum_{v \in V(T_1)} \max\{0, \dim(T_2) - d_{T_1}(v)\}$).

## Main declarations

* `Papers.arxiv_2309_15196.sierpinskiMetricDim_pathGraph_one_one`,
  `Papers.arxiv_2309_15196.sierpinskiMetricDim_pathGraph`,
  `Papers.arxiv_2309_15196.sierpinskiMetricDim_of_iso_pathGraph`,
  `Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim_pathGraph`,
  `Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim_of_iso_pathGraph`,
  `Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim_pathGraph_one_one`,
  `Papers.arxiv_2309_15196.nonemptySierpinskiMetricDim_pathGraph_two_three`.
* `Papers.arxiv_2309_15196.sum_max_metricDim_sub_degree_le_metricDim_sierpinskiProd`,
  `Papers.arxiv_2309_15196.sum_max_metricDim_sub_degree_le_sierpinskiMetricDim`.

## Source correspondence

* Section 2:
  * Proposition 2.4 (`main.tex:292-295`): `nonemptySierpinskiMetricDim_pathGraph`,
    `nonemptySierpinskiMetricDim_of_iso_pathGraph` (Slater nonempty-resolving-set convention), and
    `sierpinskiMetricDim_pathGraph`, `sierpinskiMetricDim_of_iso_pathGraph`,
    `sierpinskiMetricDim_pathGraph_one_one` (unrestricted `SimpleGraph.metricDim`).
  * Lemma 2.5 (`main.tex:312-318`):
    `sum_max_metricDim_sub_degree_le_metricDim_sierpinskiProd`,
    `sum_max_metricDim_sub_degree_le_sierpinskiMetricDim`.

## Formalization Notes

* In Proposition 2.4 (`main.tex:292-295`), the source treats every path $P_n$ ($n \ge 1$) as
  having metric dimension $1$, stating $\dim_{\mathrm{S}}(P_n, P_m) = 1$ for $n = 1$ or $m = 1$.
  Under Slater's nonempty-resolving-set convention (`nonemptySierpinskiMetricDim`),
  `nonemptySierpinskiMetricDim_pathGraph` and `nonemptySierpinskiMetricDim_of_iso_pathGraph` hold
  for all $n, m \ge 1$ including $(P_1, P_1)$ with no `2 ≤ n * m` or `[Nontrivial (V₁ × V₂)]`
  guard. Under `SimpleGraph.metricDim` (allowing $S = \emptyset$),
  `sierpinskiMetricDim_pathGraph_one_one` gives `0` when $n = m = 1$, while
  `sierpinskiMetricDim_pathGraph` gives `1` for all $n, m \ge 1$ with $nm \ge 2$. See
  `README.md#formalization-notes`.
* Lemma 2.5 (`main.tex:312-318`) is proved in strictly greater generality for all finite trees
  $T_1, T_2$, without requiring $T_2$ to be non-path.
-/

public section

namespace Papers.arxiv_2309_15196

open SimpleGraph
open scoped Papers.arxiv_2309_15196

/-! ### 1. Sierpiński Metric Dimension of Path Graphs -/

section PathProducts

/-- Every vertex in `pathGraph m` has degree at most `2`. -/
private lemma pathGraph_degree_le_two (m : ℕ) (j : Fin m) : (pathGraph m).degree j ≤ 2 := by
  rw [← (pathGraph m).card_neighborFinset_eq_degree j]
  by_contra hgt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < ((pathGraph m).neighborFinset j).card)
  rw [mem_neighborFinset, pathGraph_adj] at ha hb hc
  have := Fin.val_ne_of_ne hab
  have := Fin.val_ne_of_ne hac
  have := Fin.val_ne_of_ne hbc
  omega

/-- An endpoint `j` (`j.1 = 0` or `j.1 = m - 1`) of `pathGraph m` has degree at most `1`. -/
private lemma pathGraph_degree_le_one_of_eq_zero_or_sub_one {m : ℕ} (j : Fin m)
    (hj : j.1 = 0 ∨ j.1 = m - 1) : (pathGraph m).degree j ≤ 1 := by
  rw [← (pathGraph m).card_neighborFinset_eq_degree j]
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [mem_neighborFinset, pathGraph_adj] at ha hb
  have := a.isLt
  have := b.isLt
  exact Fin.ext (by omega)

/-- Under a period-`4` two-valued map `f : Fin n → α` (`f i = u₁` when `i.1 % 4 < 2` and `u₂`
otherwise, with `u₁ ≠ u₂`), at most one neighbor `j` of `i` in `pathGraph n` takes any prescribed
value `w`. -/
private lemma card_filter_neighborFinset_pathGraph_mod_four_le_one {α : Type*} [DecidableEq α]
    {n : ℕ} {u₁ u₂ : α} (hu : u₁ ≠ u₂) (i : Fin n) (w : α) :
    (((pathGraph n).neighborFinset i).filter
      fun j : Fin n ↦ (if j.1 % 4 < 2 then u₁ else u₂) = w).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  obtain ⟨ha_adj, ha_eq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb_adj, hb_eq⟩ := Finset.mem_filter.mp hb
  rw [mem_neighborFinset, pathGraph_adj] at ha_adj hb_adj
  by_contra hab
  have hval_ne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hpar : (a.1 % 4 < 2) ↔ ¬ (b.1 % 4 < 2) := by omega
  have heq : (if a.1 % 4 < 2 then u₁ else u₂) = (if b.1 % 4 < 2 then u₁ else u₂) :=
    ha_eq.trans hb_eq.symm
  by_cases ha4 : a.1 % 4 < 2
  · have hb4 : ¬ (b.1 % 4 < 2) := hpar.mp ha4
    simp only [ha4, hb4, ↓reduceIte] at heq
    exact hu heq
  · have hb4 : b.1 % 4 < 2 := by_contra fun hb4 ↦ ha4 (hpar.mpr hb4)
    simp only [ha4, hb4, ↓reduceIte] at heq
    exact hu heq.symm

/-- On the `1`-vertex path `pathGraph 1`, `sierpinskiMetricDim (pathGraph 1) (pathGraph 1) = 0`. -/
theorem sierpinskiMetricDim_pathGraph_one_one :
    sierpinskiMetricDim (pathGraph 1) (pathGraph 1) = 0 := by
  refine Nat.eq_zero_of_le_zero ((sierpinskiMetricDim_le _ _ id).trans_eq ?_)
  exact metricDim_of_subsingleton _

/-- For `1 ≤ n`, `1 ≤ m`, and `2 ≤ n * m`, the Sierpiński metric dimension of `pathGraph n` and
`pathGraph m` equals `1`. -/
theorem sierpinskiMetricDim_pathGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : 2 ≤ n * m) :
    sierpinskiMetricDim (pathGraph n) (pathGraph m) = 1 := by
  have hnt : Nontrivial (Fin n × Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega)
  have hne_fn : Nonempty (Fin n → Fin m) := ⟨fun _ ↦ ⟨0, hm⟩⟩
  refine le_antisymm ?_ ?_
  · let f : Fin n → Fin m := fun i ↦ if i.1 % 4 < 2 then ⟨0, hm⟩ else ⟨m - 1, by omega⟩
    let X := sierpinskiProd (pathGraph n) (pathGraph m) f
    have hX_tree : X.IsTree :=
      isTree_sierpinskiProd (isTree_pathGraph.mpr (by omega)) (isTree_pathGraph.mpr (by omega)) f
    have hX_deg : ∀ p : Fin n × Fin m, X.degree p ≤ 2 := by
      rintro ⟨i, j⟩
      rw [degree_sierpinskiProd]
      dsimp only
      by_cases hm1 : m = 1
      · subst hm1
        have hdeg0 : (pathGraph 1).degree j = 0 := by
          rw [← (pathGraph 1).card_neighborFinset_eq_degree j]
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_)
          rw [mem_neighborFinset, pathGraph_adj] at hk
          have := j.isLt; have := k.isLt; omega
        have hle_nb : (((pathGraph n).neighborFinset i).filter fun i' ↦ f i' = j).card ≤
            (pathGraph n).degree i :=
          (Finset.card_filter_le _ _).trans_eq ((pathGraph n).card_neighborFinset_eq_degree i)
        have := pathGraph_degree_le_two n i
        omega
      · have hm2 : 2 ≤ m := by omega
        have hu_ne : (⟨0, hm⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        by_cases hj : j.1 = 0 ∨ j.1 = m - 1
        · have hd1 := pathGraph_degree_le_one_of_eq_zero_or_sub_one j hj
          have hc1 := card_filter_neighborFinset_pathGraph_mod_four_le_one hu_ne i j
          exact Nat.add_le_add hd1 hc1
        · have hd2 := pathGraph_degree_le_two m j
          have hc0 : (((pathGraph n).neighborFinset i).filter fun i' ↦ f i' = j).card = 0 := by
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i' hi' ↦ ?_)
            have hfi' : (f i').1 = j.1 := congrArg Fin.val (Finset.mem_filter.mp hi').2
            by_cases hi4 : i'.1 % 4 < 2
            · simp only [f, hi4, ↓reduceIte] at hfi'; omega
            · simp only [f, hi4, ↓reduceIte] at hfi'; omega
          omega
    exact (sierpinskiMetricDim_le _ _ f).trans_eq
      (hX_tree.metricDim_eq_one_of_forall_degree_le_two hX_deg)
  · exact le_sierpinskiMetricDim_iff.mpr fun f ↦
      one_le_metricDim_of_nontrivial (sierpinskiProd (pathGraph n) (pathGraph m) f)

/-- If finite trees `T₁` and `T₂` on a nontrivial product vertex type `V₁ × V₂` are isomorphic to
`pathGraph (Fintype.card V₁)` and `pathGraph (Fintype.card V₂)`, then
`sierpinskiMetricDim T₁ T₂ = 1`. -/
theorem sierpinskiMetricDim_of_iso_pathGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nontrivial (V₁ × V₂)] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hp₁ : Nonempty (T₁ ≃g pathGraph (Fintype.card V₁)))
    (hp₂ : Nonempty (T₂ ≃g pathGraph (Fintype.card V₂))) :
    sierpinskiMetricDim T₁ T₂ = 1 := by
  obtain ⟨e₁⟩ := hp₁
  obtain ⟨e₂⟩ := hp₂
  have hn : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr hT₁.connected.nonempty
  have hm : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr hT₂.connected.nonempty
  have hnm : 2 ≤ Fintype.card V₁ * Fintype.card V₂ := by
    rw [← Fintype.card_prod]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
  exact (sierpinskiMetricDim_eq_of_iso e₁ e₂).trans (sierpinskiMetricDim_pathGraph hn hm hnm)

/-- Proposition 2.4 (Slater nonempty-resolving-set convention): for all `1 ≤ n` and `1 ≤ m`
(including `n = m = 1`), `nonemptySierpinskiMetricDim (pathGraph n) (pathGraph m) = 1`. -/
theorem nonemptySierpinskiMetricDim_pathGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    nonemptySierpinskiMetricDim (pathGraph n) (pathGraph m) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_cases hnm : 2 ≤ n * m
  · have hnt : Nontrivial (Fin n × Fin m) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        omega)
    rw [nonemptySierpinskiMetricDim_eq]
    exact sierpinskiMetricDim_pathGraph hn hm hnm
  · have hsub : Subsingleton (Fin n × Fin m) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      omega
    exact nonemptySierpinskiMetricDim_eq_one_of_subsingleton (pathGraph n) (pathGraph m)

/-- Proposition 2.4 (isomorphism-invariant tree form, Slater nonempty-resolving-set convention):
if `T₁` and `T₂` are finite path trees (including `(P_1, P_1)`), then
`nonemptySierpinskiMetricDim T₁ T₂ = 1`. -/
theorem nonemptySierpinskiMetricDim_of_iso_pathGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hp₁ : Nonempty (T₁ ≃g pathGraph (Fintype.card V₁)))
    (hp₂ : Nonempty (T₂ ≃g pathGraph (Fintype.card V₂))) :
    nonemptySierpinskiMetricDim T₁ T₂ = 1 := by
  obtain ⟨e₁⟩ := hp₁
  obtain ⟨e₂⟩ := hp₂
  have hn : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr hT₁.connected.nonempty
  have hm : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr hT₂.connected.nonempty
  exact (nonemptySierpinskiMetricDim_eq_of_iso e₁ e₂).trans
    (nonemptySierpinskiMetricDim_pathGraph hn hm)

/-- Concrete evaluation on `(pathGraph 1, pathGraph 1)` under the nonempty-resolving-set
convention: `nonemptySierpinskiMetricDim (pathGraph 1) (pathGraph 1) = 1`. -/
theorem nonemptySierpinskiMetricDim_pathGraph_one_one :
    nonemptySierpinskiMetricDim (pathGraph 1) (pathGraph 1) = 1 :=
  nonemptySierpinskiMetricDim_pathGraph (by decide) (by decide)

/-- Concrete evaluation on `(pathGraph 2, pathGraph 3)` under the nonempty-resolving-set
convention: `nonemptySierpinskiMetricDim (pathGraph 2) (pathGraph 3) = 1`. -/
theorem nonemptySierpinskiMetricDim_pathGraph_two_three :
    nonemptySierpinskiMetricDim (pathGraph 2) (pathGraph 3) = 1 :=
  nonemptySierpinskiMetricDim_pathGraph (by decide) (by decide)

end PathProducts

/-! ### 2. Degree-Deficit Lower Bound for Sierpiński Products of Trees -/

section DegreeDeficitLowerBound

variable {V₁ V₂ : Type*}

/-- **Degree-deficit lower bound for a Sierpiński product over a tree**: for any finite tree `T₁`,
finite connected graph `H`, and function `f : V₁ → V₂`,
`∑ v : V₁, max 0 (H.metricDim - T₁.degree v) ≤ (sierpinskiProd T₁ H f).metricDim`. -/
theorem sum_max_metricDim_sub_degree_le_metricDim_sierpinskiProd
    [Fintype V₁] [Finite V₂] {T₁ : SimpleGraph V₁} [T₁.LocallyFinite]
    {H : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hH : H.Connected) (f : V₁ → V₂) :
    ∑ v : V₁, max (0 : ℤ) ((H.metricDim : ℤ) - (T₁.degree v : ℤ)) ≤
      ((sierpinskiProd T₁ H f).metricDim : ℤ) := by
  let N : V₁ → Finset V₁ := fun v ↦ T₁.neighborFinset v
  have hN_card : ∀ v : V₁, (N v).card = T₁.degree v := fun v ↦ T₁.card_neighborFinset_eq_degree v
  have hN_mem : ∀ v u : V₁, u ∈ N v ↔ T₁.Adj v u := fun v u ↦ T₁.mem_neighborFinset v u
  classical
  let X := sierpinskiProd T₁ H f
  have hX_conn : X.Connected := connected_sierpinskiProd hT₁.connected hH f
  obtain ⟨B, hB_card, hB_gen⟩ := X.exists_finset_card_eq_metricDim
  have hper_v : ∀ v : V₁,
      max (0 : ℤ) ((H.metricDim : ℤ) - (T₁.degree v : ℤ)) ≤
        ((B.filter fun p ↦ p.1 = v).card : ℤ) := by
    intro v
    let Bv : Finset (V₁ × V₂) := B.filter fun p ↦ p.1 = v
    change max (0 : ℤ) ((H.metricDim : ℤ) - (T₁.degree v : ℤ)) ≤ (Bv.card : ℤ)
    let Sv : Finset V₂ := Bv.image Prod.snd ∪ (N v).image f
    have hSv_gen : H.IsMetricGenerator (Sv : Set V₂) := by
      rw [hH.isMetricGenerator_iff_dist]
      intro x y hxy
      have hvxy : (v, x) ≠ (v, y) := fun h ↦ hxy (Prod.mk.inj h).2
      obtain ⟨⟨v', z⟩, hsB, hdiff⟩ := (hX_conn.isMetricGenerator_iff_dist _).mp hB_gen hvxy
      by_cases hvv' : v' = v
      · subst hvv'
        have hz_mem : z ∈ (Sv : Set V₂) := Finset.mem_coe.mpr <|
          Finset.mem_union_left _ <| Finset.mem_image.mpr
            ⟨(v', z), Finset.mem_filter.mpr ⟨hsB, rfl⟩, rfl⟩
        refine ⟨z, hz_mem, ?_⟩
        dsimp only [X] at hdiff
        rwa [dist_sierpinskiProd_same_fst, dist_sierpinskiProd_same_fst] at hdiff
      · obtain ⟨p, hp⟩ := (hT₁.connected v v').exists_isPath
        cases p with
        | nil => exact (hvv' rfl).elim
        | @cons _ u _ hadj q =>
          obtain ⟨_, hv_not⟩ := (Walk.cons_isPath_iff _ _).mp hp
          have hv'_mem : v' ∈ T₁.bridgeReachSet u v :=
            mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
              ⟨q, fun he ↦ hv_not (Walk.snd_mem_support_of_mem_edges q he)⟩)
          have hd_x := dist_sierpinskiProd_of_adj_bridgeReachSet hT₁ hH f hadj
            (x := (v, x)) (y := (v', z)) (T₁.self_mem_bridgeReachSet v u) hv'_mem
          have hd_y := dist_sierpinskiProd_of_adj_bridgeReachSet hT₁ hH f hadj
            (x := (v, y)) (y := (v', z)) (T₁.self_mem_bridgeReachSet v u) hv'_mem
          rw [dist_sierpinskiProd_same_fst, X.dist_comm (u := (v, x)) (v := (v', z)),
            H.dist_comm (u := x) (v := f u)] at hd_x
          rw [dist_sierpinskiProd_same_fst, X.dist_comm (u := (v, y)) (v := (v', z)),
            H.dist_comm (u := y) (v := f u)] at hd_y
          have hfu_mem : f u ∈ (Sv : Set V₂) := Finset.mem_coe.mpr <|
            Finset.mem_union_right _ <| Finset.mem_image.mpr
              ⟨u, (hN_mem v u).mpr hadj, rfl⟩
          dsimp only [X] at hd_x hd_y hdiff
          exact ⟨f u, hfu_mem, fun heq ↦ hdiff (by omega)⟩
    have hdim_le : H.metricDim ≤ Sv.card := metricDim_le_of_isMetricGenerator hSv_gen
    have hSv_card : Sv.card ≤ Bv.card + T₁.degree v := by
      calc Sv.card
          ≤ (Bv.image Prod.snd).card + ((N v).image f).card := Finset.card_union_le _ _
        _ ≤ Bv.card + (N v).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = Bv.card + T₁.degree v := by rw [hN_card v]
    omega
  have hsum_B : (∑ v : V₁, ((B.filter fun p ↦ p.1 = v).card : ℤ)) = (X.metricDim : ℤ) := by
    rw [← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise (s := B) (f := Prod.fst) (t := Finset.univ)
        (fun p _ ↦ Finset.mem_univ p.1),
      hB_card]
  exact (Finset.sum_le_sum fun v _ ↦ hper_v v).trans_eq hsum_B

/-- For finite trees `T₁` and `T₂`, the Sierpiński metric dimension satisfies the degree-deficit
lower bound `∑ v : V₁, max 0 (T₂.metricDim - T₁.degree v) ≤ sierpinskiMetricDim T₁ T₂`. -/
theorem sum_max_metricDim_sub_degree_le_sierpinskiMetricDim
    [Fintype V₁] [Finite V₂] {T₁ : SimpleGraph V₁} [T₁.LocallyFinite]
    {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) :
    ∑ v : V₁, max (0 : ℤ) ((T₂.metricDim : ℤ) - (T₁.degree v : ℤ)) ≤
      (sierpinskiMetricDim T₁ T₂ : ℤ) := by
  have : Nonempty V₂ := hT₂.connected.nonempty
  have : Nonempty (V₁ → V₂) := inferInstance
  obtain ⟨f, hf⟩ := exists_eq_sierpinskiMetricDim T₁ T₂
  rw [← hf]
  exact sum_max_metricDim_sub_degree_le_metricDim_sierpinskiProd hT₁ hT₂.connected f

end DegreeDeficitLowerBound

end Papers.arxiv_2309_15196
