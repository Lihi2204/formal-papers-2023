/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Wang, Xinmin Hou, Yue Ma, "Spectral
   extrema of graphs with bounded clique number and matching number", arXiv:2302.04695v1,
   https://arxiv.org/abs/2302.04695v1, DOI: https://doi.org/10.1016/j.laa.2023.03.026. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Core Definitions for Spectral Extrema with Bounded Clique and Matching Number

This module defines the paper-level objects of Wang, Hou, and Ma (arXiv:2302.04695) on canonical
`SimpleGraph` carriers:
- `IsMatchingFree` and `IsForbiddenFree` (the `{K_{k+1}, M_{s+1}}`-free property),
- `exCliqueMatching` (`ex(n, {K_{k+1}, M_{s+1}})`) and `spexCliqueMatching`
  (`spex(n, {K_{k+1}, M_{s+1}})`),
- `extremalGraph` (`G_k(n, s) = T_{k-1}(s) ∨ \overline{K_{n-s}}`) and its isomorphism to
  `SimpleGraph.completeMultipartiteGraphFin (extremalPartSizes k n s)`,
- the set-switching operation `setSwitch` (`G_{S → T}`) and vertex-switching `vertexSwitch`
  (`G_{u → v}`).
-/

public section

namespace Papers.arxiv_2302_04695

open SimpleGraph

section ForbiddenFree

variable {V W : Type*}

/-- A graph `G` is `M_m`-free if it contains no matching of `m` edges. -/
def IsMatchingFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ¬ G.HasMatchingOfSize m

theorem isMatchingFree_def (G : SimpleGraph V) (m : ℕ) :
    IsMatchingFree G m ↔ ¬ G.HasMatchingOfSize m := by
  rfl

@[simp]
theorem isMatchingFree_iff {G : SimpleGraph V} {m : ℕ} :
    IsMatchingFree G m ↔ ¬ G.HasMatchingOfSize m := by
  rfl

theorem isMatchingFree_succ_iff_maxMatchingSize_le [Fintype V] {G : SimpleGraph V} {s : ℕ} :
    IsMatchingFree G (s + 1) ↔ G.maxMatchingSize ≤ s := by
  rw [isMatchingFree_def, G.hasMatchingOfSize_iff_le_maxMatchingSize]
  omega

theorem isMatchingFree_bot (s : ℕ) : IsMatchingFree (⊥ : SimpleGraph V) (s + 1) := by
  rintro ⟨M, hM, hcard⟩
  have hne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hne
  have hedge : e ∈ (⊥ : SimpleGraph V).edgeSet := hM.1 he
  induction e using Sym2.ind with
  | _ u v => exact hedge

private lemma hasMatchingOfSize_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) {m : ℕ} (h : GA.HasMatchingOfSize m) : GB.HasMatchingOfSize m := by
  classical
  obtain ⟨M, hM, hcard⟩ := h
  refine ⟨M.image (Sym2.map f), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    induction y using Sym2.ind with
    | _ u v =>
      have hadj : GA.Adj u v := hM.1 hy
      exact f.map_rel_iff.mpr hadj
  · intro x hx y hy hne
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hne₀ : x₀ ≠ y₀ := fun h ↦ hne (congrArg (Sym2.map f) h)
    refine Set.disjoint_left.mpr fun w hwx hwy ↦ ?_
    change w ∈ Sym2.map f x₀ at hwx
    change w ∈ Sym2.map f y₀ at hwy
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hwx
    obtain ⟨v, hv, heq⟩ := Sym2.mem_map.mp hwy
    have huv : u = v := f.injective heq.symm
    subst huv
    exact Set.disjoint_left.mp (hM.2 hx₀ hy₀ hne₀) hu hv
  · rw [Finset.card_image_of_injective M (Sym2.map.injective f.injective), hcard]

private lemma cliqueFree_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) {n : ℕ} (hcf : GA.CliqueFree n) : GB.CliqueFree n := by
  classical
  intro t ht
  refine hcf (t.image f.symm) ⟨?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hne₀ : x₀ ≠ y₀ := fun h ↦ hne (congrArg f.symm h)
    exact f.symm.map_rel_iff.mpr (ht.1 hx₀ hy₀ hne₀)
  · rw [Finset.card_image_of_injective t f.symm.injective, ht.card_eq]

theorem isMatchingFree_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} :
    IsMatchingFree G m ↔ IsMatchingFree H m :=
  ⟨fun h hm ↦ h (hasMatchingOfSize_of_iso e.symm hm),
    fun h hm ↦ h (hasMatchingOfSize_of_iso e hm)⟩

/-- A graph `G` is `{K_{k+1}, M_{s+1}}`-free. -/
def IsForbiddenFree (G : SimpleGraph V) (k s : ℕ) : Prop :=
  G.CliqueFree (k + 1) ∧ IsMatchingFree G (s + 1)

theorem isForbiddenFree_def (G : SimpleGraph V) (k s : ℕ) :
    IsForbiddenFree G k s ↔ G.CliqueFree (k + 1) ∧ IsMatchingFree G (s + 1) := by
  rfl

@[simp]
theorem isForbiddenFree_iff {G : SimpleGraph V} {k s : ℕ} :
    IsForbiddenFree G k s ↔ G.CliqueFree (k + 1) ∧ IsMatchingFree G (s + 1) := by
  rfl

theorem isForbiddenFree_bot {k s : ℕ} (hk : 1 ≤ k) :
    IsForbiddenFree (⊥ : SimpleGraph V) k s := by
  refine ⟨?_, isMatchingFree_bot s⟩
  intro t ht
  have hcard : t.card = k + 1 := ht.card_eq
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
  exact ht.1 hu hv huv

theorem isForbiddenFree_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k s : ℕ} :
    IsForbiddenFree G k s ↔ IsForbiddenFree H k s := by
  rw [isForbiddenFree_def, isForbiddenFree_def]
  exact and_congr
    ⟨fun h ↦ cliqueFree_of_iso e h, fun h ↦ cliqueFree_of_iso e.symm h⟩
    (isMatchingFree_congr e)

end ForbiddenFree

section ExAndSpex

/-- The Turán number `ex(n, {K_{k+1}, M_{s+1}})`: the maximum number of edges of an `n`-vertex
`{K_{k+1}, M_{s+1}}`-free simple graph. -/
noncomputable def exCliqueMatching (n k s : ℕ) : ℕ :=
  let := Classical.decPred (fun G : SimpleGraph (Fin n) ↦ IsForbiddenFree G k s)
  (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ IsForbiddenFree G k s).sup
    fun G ↦ let := Classical.decRel G.Adj; G.edgeFinset.card

theorem exCliqueMatching_def (n k s : ℕ) :
    exCliqueMatching n k s =
      let := Classical.decPred (fun G : SimpleGraph (Fin n) ↦ IsForbiddenFree G k s)
      (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ IsForbiddenFree G k s).sup
        fun G ↦ let := Classical.decRel G.Adj; G.edgeFinset.card := by
  rfl

theorem card_edgeFinset_le_exCliqueMatching {n k s : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsForbiddenFree G k s) :
    G.edgeFinset.card ≤ exCliqueMatching n k s := by
  rw [exCliqueMatching_def]
  let := Classical.decPred (fun H : SimpleGraph (Fin n) ↦ IsForbiddenFree H k s)
  have hmem : G ∈ Finset.univ.filter (fun H : SimpleGraph (Fin n) ↦ IsForbiddenFree H k s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
  have hle := Finset.le_sup (f := fun H : SimpleGraph (Fin n) ↦
    let := Classical.decRel H.Adj; H.edgeFinset.card) hmem
  convert hle using 1
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

theorem exCliqueMatching_le {n k s m : ℕ}
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsForbiddenFree G k s → G.edgeFinset.card ≤ m) :
    exCliqueMatching n k s ≤ m := by
  rw [exCliqueMatching_def]
  let := Classical.decPred (fun H : SimpleGraph (Fin n) ↦ IsForbiddenFree H k s)
  refine Finset.sup_le fun G hG ↦ ?_
  let := Classical.decRel G.Adj
  exact h G (Finset.mem_filter.mp hG).2

/-- The Brualdi–Solheid–Turán spectral extremal number `spex(n, {K_{k+1}, M_{s+1}})`:
the maximum adjacency spectral radius of an `n`-vertex `{K_{k+1}, M_{s+1}}`-free simple graph. -/
noncomputable def spexCliqueMatching (n k s : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ G : SimpleGraph (Fin n), IsForbiddenFree G k s ∧
    (let := Classical.decRel G.Adj; G.adjSpectralRadius = r) }

theorem spexCliqueMatching_def (n k s : ℕ) :
    spexCliqueMatching n k s =
      sSup { r : ℝ | ∃ G : SimpleGraph (Fin n), IsForbiddenFree G k s ∧
        (let := Classical.decRel G.Adj; G.adjSpectralRadius = r) } := by
  rfl

private theorem adjSpectralRadius_decidable_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjSpectralRadius V _ G d₁ = @SimpleGraph.adjSpectralRadius V _ G d₂ := by
  have hsub : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hsub
  rfl

private theorem bddAbove_spexSet (n k s : ℕ) :
    BddAbove { r : ℝ | ∃ G : SimpleGraph (Fin n), IsForbiddenFree G k s ∧
      (let := Classical.decRel G.Adj; G.adjSpectralRadius = r) } := by
  refine Set.Finite.bddAbove ?_
  refine (Set.finite_univ (α := SimpleGraph (Fin n))).image
    (fun G : SimpleGraph (Fin n) ↦ let := Classical.decRel G.Adj; G.adjSpectralRadius)
    |>.subset ?_
  rintro r ⟨G, -, rfl⟩
  exact ⟨G, Set.mem_univ G, rfl⟩

private theorem nonempty_spexSet {n k s : ℕ} (hk : 1 ≤ k) :
    { r : ℝ | ∃ G : SimpleGraph (Fin n), IsForbiddenFree G k s ∧
      (let := Classical.decRel G.Adj; G.adjSpectralRadius = r) }.Nonempty := by
  let := Classical.decRel (⊥ : SimpleGraph (Fin n)).Adj
  exact ⟨(⊥ : SimpleGraph (Fin n)).adjSpectralRadius, ⊥, isForbiddenFree_bot hk, rfl⟩

theorem adjSpectralRadius_le_spexCliqueMatching {n k s : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsForbiddenFree G k s) :
    G.adjSpectralRadius ≤ spexCliqueMatching n k s := by
  rw [spexCliqueMatching_def]
  refine le_csSup (bddAbove_spexSet n k s) ⟨G, hG, ?_⟩
  exact adjSpectralRadius_decidable_congr G _ _

theorem spexCliqueMatching_le {n k s : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsForbiddenFree G k s → G.adjSpectralRadius ≤ r) :
    spexCliqueMatching n k s ≤ r := by
  rw [spexCliqueMatching_def]
  refine csSup_le (nonempty_spexSet hk) ?_
  rintro _ ⟨G, hG, rfl⟩
  let := Classical.decRel G.Adj
  exact h G hG

theorem exists_spexCliqueMatching_eq {n k s : ℕ} (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin n), IsForbiddenFree G k s ∧
      (let := Classical.decRel G.Adj; G.adjSpectralRadius = spexCliqueMatching n k s) := by
  classical
  let F : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ IsForbiddenFree G k s
  have hFne : F.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isForbiddenFree_bot hk⟩⟩
  let f : SimpleGraph (Fin n) → ℝ :=
    fun G ↦ let := Classical.decRel G.Adj; G.adjSpectralRadius
  obtain ⟨G, hGF, hGmax⟩ := Finset.exists_max_image F f hFne
  have hGfree : IsForbiddenFree G k s := (Finset.mem_filter.mp hGF).2
  refine ⟨G, hGfree, le_antisymm ?_ ?_⟩
  · let := Classical.decRel G.Adj
    exact adjSpectralRadius_le_spexCliqueMatching G hGfree
  · refine spexCliqueMatching_le hk fun H dH hH ↦ ?_
    have hHF : H ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
    have hle : f H ≤ f G := hGmax H hHF
    rw [adjSpectralRadius_decidable_congr H dH (Classical.decRel H.Adj)]
    exact hle

end ExAndSpex

section ExtremalGraph

/-- The part-size vector of `G_k(n, s) = T_{k-1}(s) ∨ \overline{K_{n-s}}`:
the first `k - 1` parts partition `s` as equitably as possible, and the last part has size `n - s`.
-/
def extremalPartSizes (k n s : ℕ) : Fin k → ℕ :=
  fun i ↦
    if i.val < k - 1 then
      s / (k - 1) + if i.val < s % (k - 1) then 1 else 0
    else
      n - s

theorem extremalPartSizes_def (k n s : ℕ) :
    extremalPartSizes k n s = fun i ↦
      if i.val < k - 1 then
        s / (k - 1) + if i.val < s % (k - 1) then 1 else 0
      else
        n - s := by
  rfl

@[simp]
theorem extremalPartSizes_apply (k n s : ℕ) (i : Fin k) :
    extremalPartSizes k n s i =
      if i.val < k - 1 then
        s / (k - 1) + if i.val < s % (k - 1) then 1 else 0
      else
        n - s := by
  rfl

theorem sum_extremalPartSizes_lt {k n s : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < k - 1),
      extremalPartSizes k n s i = s := by
  have hk1 : 0 < k - 1 := by omega
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < k - 1),
        extremalPartSizes k n s i =
      ∑ j : Fin (k - 1), (s / (k - 1) + if j.val < s % (k - 1) then 1 else 0) := by
    refine Finset.sum_nbij'
      (fun i ↦ ⟨i.val % (k - 1), Nat.mod_lt _ hk1⟩)
      (fun j ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro i hi
      have hlt : i.val < k - 1 := (Finset.mem_filter.mp hi).2
      ext
      exact Nat.mod_eq_of_lt hlt
    · intro j _
      ext
      exact Nat.mod_eq_of_lt j.isLt
    · intro i hi
      have hlt : i.val < k - 1 := (Finset.mem_filter.mp hi).2
      simp [extremalPartSizes_apply, hlt, Nat.mod_eq_of_lt hlt]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have hrem : (∑ j : Fin (k - 1), if j.val < s % (k - 1) then 1 else 0) = s % (k - 1) := by
    rw [Finset.sum_boole]
    have hlt : s % (k - 1) < k - 1 := Nat.mod_lt s hk1
    have hcard :
        (Finset.univ.filter (fun j : Fin (k - 1) ↦ j.val < s % (k - 1))).card =
          s % (k - 1) := by
      let emb : Fin (s % (k - 1)) ↪ Fin (k - 1) :=
        ⟨fun x ↦ ⟨x.val, lt_trans x.isLt hlt⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hbij :
          Finset.univ.filter (fun j : Fin (k - 1) ↦ j.val < s % (k - 1)) =
            (Finset.univ : Finset (Fin (s % (k - 1)))).map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
        · rintro ⟨x, rfl⟩; exact x.isLt
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simpa using hcard
  rw [hrem, Nat.div_add_mod]

theorem sum_extremalPartSizes {k n s : ℕ} (hk : 2 ≤ k) (hsn : s ≤ n) :
    ∑ i : Fin k, extremalPartSizes k n s i = n := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin k ↦ i.val < k - 1) (f := extremalPartSizes k n s)
  rw [← hsplit, sum_extremalPartSizes_lt hk]
  have hlast :
      Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < k - 1) = {⟨k - 1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hlast, Finset.sum_singleton, extremalPartSizes_apply]
  simp only [lt_self_iff_false, ↓reduceIte]
  omega

/-- The extremal graph `G_k(n, s) = T_{k-1}(s) ∨ \overline{K_{n-s}}` on `Fin n`.
Vertices `v` with `v.val < s` form `T_{k-1}(s)` (adjacent iff distinct residues mod `k - 1`),
vertices with `s ≤ v.val` form an independent set `\overline{K_{n-s}}`, and every vertex in the
first group is adjacent to every vertex in the second group. -/
def extremalGraph (k n s : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val < s ∧ v.val < s ∧ u.val % (k - 1) ≠ v.val % (k - 1)) ∨
    (u.val < s ∧ s ≤ v.val) ∨
    (s ≤ u.val ∧ v.val < s)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · omega
    · omega⟩

@[simp]
theorem extremalGraph_adj {k n s : ℕ} {u v : Fin n} :
    (extremalGraph k n s).Adj u v ↔
      (u.val < s ∧ v.val < s ∧ u.val % (k - 1) ≠ v.val % (k - 1)) ∨
      (u.val < s ∧ s ≤ v.val) ∨
      (s ≤ u.val ∧ v.val < s) := by
  rfl

instance instDecidableRelExtremalGraphAdj (k n s : ℕ) :
    DecidableRel (extremalGraph k n s).Adj :=
  fun _ _ ↦ decidable_of_iff _ extremalGraph_adj.symm

/-- Vertex coloring of `G_k(n, s)` with `k` colors. -/
def extremalGraphColoring {k n s : ℕ} (hk : 2 ≤ k) :
    (extremalGraph k n s).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk
    (fun v ↦ if v.val < s then ⟨v.val % (k - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
      else ⟨k - 1, by omega⟩)
    (by
      intro u v huv hcol
      rw [extremalGraph_adj] at huv
      rcases huv with ⟨hu, hv, hne⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [hu, hv, ↓reduceIte, Fin.mk.injEq] at hcol
        exact hne hcol
      · have hnv : ¬ v.val < s := by omega
        simp only [hu, hnv, ↓reduceIte, Fin.mk.injEq] at hcol
        have hlt : u.val % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
        omega
      · have hnu : ¬ u.val < s := by omega
        simp only [hnu, hv, ↓reduceIte, Fin.mk.injEq] at hcol
        have hlt : v.val % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
        omega)

theorem extremalGraph_cliqueFree {k n s : ℕ} (hk : 2 ≤ k) :
    (extremalGraph k n s).CliqueFree (k + 1) := by
  have hcol : (extremalGraph k n s).Colorable k := ⟨extremalGraphColoring hk⟩
  exact hcol.cliqueFree (Nat.lt_succ_self k)

theorem extremalGraph_isMatchingFree (k n s : ℕ) :
    IsMatchingFree (extremalGraph k n s) (s + 1) := by
  rw [isMatchingFree_succ_iff_maxMatchingSize_le, SimpleGraph.maxMatchingSize_le_iff]
  intro M hM
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < s)
  have hScard : S.card ≤ s := by
    have hsub : S.image Fin.val ⊆ Finset.range s := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    calc S.card = (S.image Fin.val).card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.range s).card := Finset.card_le_card hsub
      _ = s := Finset.card_range s
  have hhit : ∀ e : { x // x ∈ M }, ∃ v ∈ S, v ∈ e.1 := by
    rintro ⟨e, he⟩
    have hedge : e ∈ (extremalGraph k n s).edgeSet := hM.1 he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (extremalGraph k n s).Adj u v := hedge
      rw [extremalGraph_adj] at hadj
      rcases hadj with ⟨hu, _, _⟩ | ⟨hu, _⟩ | ⟨_, hv⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Sym2.mem_mk_left u v⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Sym2.mem_mk_left u v⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Sym2.mem_mk_right u v⟩
  classical
  choose f hfS hfe using hhit
  have hle : M.attach.card ≤ S.card := by
    calc M.attach.card = (M.attach.image f).card := by
          refine (Finset.card_image_of_injective M.attach ?_).symm
          intro e₁ e₂ hEq
          by_contra hne
          have hne' : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
          have hdisj : Disjoint (e₁.1 : Set (Fin n)) (e₂.1 : Set (Fin n)) :=
            hM.2 e₁.2 e₂.2 hne'
          exact Set.disjoint_left.mp hdisj (hfe e₁) (hEq ▸ hfe e₂)
      _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun e _ ↦ hfS e)
  rw [Finset.card_attach] at hle
  exact le_trans hle hScard

theorem extremalGraph_isForbiddenFree {k n s : ℕ} (hk : 2 ≤ k) :
    IsForbiddenFree (extremalGraph k n s) k s :=
  ⟨extremalGraph_cliqueFree hk, extremalGraph_isMatchingFree k n s⟩

theorem adjSpectralRadius_extremalGraph_le_spexCliqueMatching {k n s : ℕ} (hk : 2 ≤ k) :
    (extremalGraph k n s).adjSpectralRadius ≤ spexCliqueMatching n k s :=
  adjSpectralRadius_le_spexCliqueMatching (extremalGraph k n s) (extremalGraph_isForbiddenFree hk)

theorem card_edgeFinset_extremalGraph_le_exCliqueMatching {k n s : ℕ} (hk : 2 ≤ k) :
    (extremalGraph k n s).edgeFinset.card ≤ exCliqueMatching n k s :=
  card_edgeFinset_le_exCliqueMatching (extremalGraph k n s) (extremalGraph_isForbiddenFree hk)

private lemma div_lt_extremalPartSizes {k n s m : ℕ} (hk : 2 ≤ k) (hm : m < s) :
    m / (k - 1) <
      extremalPartSizes k n s ⟨m % (k - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
  have hk1 : 0 < k - 1 := by omega
  have hmod : m % (k - 1) < k - 1 := Nat.mod_lt m hk1
  simp only [extremalPartSizes_apply, hmod, ↓reduceIte]
  have hdiv : (k - 1) * (m / (k - 1)) + m % (k - 1) = m := Nat.div_add_mod m (k - 1)
  have hsdiv : (k - 1) * (s / (k - 1)) + s % (k - 1) = s := Nat.div_add_mod s (k - 1)
  split_ifs with hlt
  · by_contra hge
    have h1 : (k - 1) * (s / (k - 1) + 1) ≤ (k - 1) * (m / (k - 1)) :=
      Nat.mul_le_mul_left (k - 1) (by omega)
    have h2 : (k - 1) * (s / (k - 1) + 1) = (k - 1) * (s / (k - 1)) + (k - 1) := by ring
    have h3 : s % (k - 1) < k - 1 := Nat.mod_lt s hk1
    omega
  · by_contra hge
    have h1 : (k - 1) * (s / (k - 1)) ≤ (k - 1) * (m / (k - 1)) :=
      Nat.mul_le_mul_left (k - 1) (by omega)
    omega

private lemma mul_add_lt_of_lt_extremalPartSizes {k n s : ℕ} {i : Fin k}
    (hi : i.val < k - 1) {j : ℕ} (hj : j < extremalPartSizes k n s i) :
    j * (k - 1) + i.val < s := by
  simp only [extremalPartSizes_apply, hi, ↓reduceIte] at hj
  have hsdiv : (k - 1) * (s / (k - 1)) + s % (k - 1) = s := Nat.div_add_mod s (k - 1)
  split_ifs at hj with hmod
  · have h1 : j ≤ s / (k - 1) := by omega
    rcases Nat.lt_or_eq_of_le h1 with hlt1 | heq1
    · have h2 : (j + 1) * (k - 1) ≤ (s / (k - 1)) * (k - 1) :=
        Nat.mul_le_mul_right (k - 1) hlt1
      have h3 : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
      have h4 : (s / (k - 1)) * (k - 1) = (k - 1) * (s / (k - 1)) := mul_comm _ _
      omega
    · rw [heq1]
      have h4 : (s / (k - 1)) * (k - 1) = (k - 1) * (s / (k - 1)) := mul_comm _ _
      omega
  · have h1 : j + 1 ≤ s / (k - 1) := by omega
    have h2 : (j + 1) * (k - 1) ≤ (s / (k - 1)) * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) h1
    have h3 : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
    have h4 : (s / (k - 1)) * (k - 1) = (k - 1) * (s / (k - 1)) := mul_comm _ _
    omega

private def toMultipartite (k n s : ℕ) (hk : 2 ≤ k) (v : Fin n) :
    Σ i : Fin k, Fin (extremalPartSizes k n s i) :=
  if hv : v.val < s then
    ⟨⟨v.val % (k - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
     ⟨v.val / (k - 1), div_lt_extremalPartSizes hk hv⟩⟩
  else
    ⟨⟨k - 1, by omega⟩, ⟨v.val - s, by
      simp only [extremalPartSizes_apply, lt_self_iff_false, ↓reduceIte]
      omega⟩⟩

private lemma toMultipartite_lt (k n s : ℕ) (hk : 2 ≤ k) {v : Fin n} (hv : v.val < s) :
    toMultipartite k n s hk v =
      ⟨⟨v.val % (k - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
       ⟨v.val / (k - 1), div_lt_extremalPartSizes hk hv⟩⟩ := by
  simp [toMultipartite, hv]

private lemma toMultipartite_ge (k n s : ℕ) (hk : 2 ≤ k) {v : Fin n} (hv : s ≤ v.val) :
    toMultipartite k n s hk v =
      ⟨⟨k - 1, by omega⟩, ⟨v.val - s, by
        simp only [extremalPartSizes_apply, lt_self_iff_false, ↓reduceIte]
        omega⟩⟩ := by
  have hnv : ¬ v.val < s := by omega
  simp [toMultipartite, hnv]

private def ofMultipartite (k n s : ℕ) (hsn : s ≤ n)
    (p : Σ i : Fin k, Fin (extremalPartSizes k n s i)) : Fin n :=
  if hp : p.1.val < k - 1 then
    ⟨p.2.val * (k - 1) + p.1.val,
      lt_of_lt_of_le (mul_add_lt_of_lt_extremalPartSizes hp p.2.isLt) hsn⟩
  else
    ⟨s + p.2.val, by
      have hlt := p.2.isLt
      simp only [extremalPartSizes_apply, hp, ↓reduceIte] at hlt
      omega⟩

private lemma ofMultipartite_lt (k n s : ℕ) (hsn : s ≤ n) {i : Fin k} (hi : i.val < k - 1)
    (j : Fin (extremalPartSizes k n s i)) :
    ofMultipartite k n s hsn ⟨i, j⟩ =
      ⟨j.val * (k - 1) + i.val,
        lt_of_lt_of_le (mul_add_lt_of_lt_extremalPartSizes hi j.isLt) hsn⟩ := by
  simp [ofMultipartite, hi]

private lemma ofMultipartite_ge (k n s : ℕ) (hsn : s ≤ n) {i : Fin k} (hi : ¬ i.val < k - 1)
    (j : Fin (extremalPartSizes k n s i)) :
    ofMultipartite k n s hsn ⟨i, j⟩ =
      ⟨s + j.val, by
        have hlt := j.isLt
        simp only [extremalPartSizes_apply, hi, ↓reduceIte] at hlt
        omega⟩ := by
  simp [ofMultipartite, hi]

/-- Explicit graph isomorphism `G_k(n, s) ≃g completeMultipartiteGraphFin (extremalPartSizes k n s)`
for `2 ≤ k` and `s ≤ n`. -/
def extremalGraphIsoCompleteMultipartite {k n s : ℕ} (hk : 2 ≤ k) (hsn : s ≤ n) :
    extremalGraph k n s ≃g SimpleGraph.completeMultipartiteGraphFin (extremalPartSizes k n s) where
  toFun := toMultipartite k n s hk
  invFun := ofMultipartite k n s hsn
  left_inv v := by
    by_cases hv : v.val < s
    · have hmod : v.val % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
      rw [toMultipartite_lt k n s hk hv, ofMultipartite_lt k n s hsn hmod]
      ext
      dsimp only
      have hdiv := Nat.div_add_mod v.val (k - 1)
      have hcomm : v.val / (k - 1) * (k - 1) = (k - 1) * (v.val / (k - 1)) := mul_comm _ _
      omega
    · rw [toMultipartite_ge k n s hk (by omega),
        ofMultipartite_ge k n s hsn (Nat.lt_irrefl (k - 1))]
      ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨i, j⟩
    by_cases hi : i.val < k - 1
    · have hlt_s : j.val * (k - 1) + i.val < s := mul_add_lt_of_lt_extremalPartSizes hi j.isLt
      rw [ofMultipartite_lt k n s hsn hi, toMultipartite_lt k n s hk hlt_s]
      have h1 : (j.val * (k - 1) + i.val) % (k - 1) = i.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
      have h2 : (j.val * (k - 1) + i.val) / (k - 1) = j.val := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < k - 1), Nat.div_eq_of_lt hi, add_zero]
      have hf : (⟨(j.val * (k - 1) + i.val) % (k - 1),
          lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin k) = i := Fin.ext h1
      refine Sigma.ext hf ?_
      exact (Fin.heq_ext_iff (congrArg (extremalPartSizes k n s) hf)).mpr h2
    · have hi_eq : (⟨k - 1, by omega⟩ : Fin k) = i := by
        ext; change k - 1 = i.val; omega
      rw [ofMultipartite_ge k n s hsn hi, toMultipartite_ge k n s hk (Nat.le_add_right s j.val)]
      refine Sigma.ext hi_eq ?_
      exact (Fin.heq_ext_iff (congrArg (extremalPartSizes k n s) hi_eq)).mpr (by simp)
  map_rel_iff' := by
    intro u v
    dsimp only [Equiv.coe_fn_mk]
    rw [SimpleGraph.completeMultipartiteGraphFin_adj, extremalGraph_adj]
    by_cases hu : u.val < s <;> by_cases hv : v.val < s
    · rw [toMultipartite_lt k n s hk hu, toMultipartite_lt k n s hk hv]
      simp only [ne_eq, Fin.mk.injEq]
      constructor
      · intro hne; exact Or.inl ⟨hu, hv, hne⟩
      · rintro (⟨_, _, hne⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact hne
        · omega
        · omega
    · rw [toMultipartite_lt k n s hk hu, toMultipartite_ge k n s hk (by omega)]
      have hmod : u.val % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
      simp only [ne_eq, Fin.mk.injEq]
      constructor
      · intro _; exact Or.inr (Or.inl ⟨hu, by omega⟩)
      · intro _; omega
    · rw [toMultipartite_ge k n s hk (by omega), toMultipartite_lt k n s hk hv]
      have hmod : v.val % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
      simp only [ne_eq, Fin.mk.injEq]
      constructor
      · intro _; exact Or.inr (Or.inr ⟨by omega, hv⟩)
      · intro _; omega
    · rw [toMultipartite_ge k n s hk (by omega), toMultipartite_ge k n s hk (by omega)]
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> omega

end ExtremalGraph

section Switching

variable {V : Type*}

/-- The union of neighborhoods `N_G(S)` of a vertex subset `S`. -/
def setNeighbor [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ u ∈ S, G.Adj u v

theorem setNeighbor_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    setNeighbor G S = Finset.univ.filter fun v ↦ ∃ u ∈ S, G.Adj u v := by
  rfl

@[simp]
theorem mem_setNeighbor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {v : V} : v ∈ setNeighbor G S ↔ ∃ u ∈ S, G.Adj u v := by
  simp [setNeighbor_def]

variable [DecidableEq V]

/-- The set-switching operation `G_{S → T}`: deletes all edges incident to `S` and connects every
vertex in `S` to every vertex in `N_G(T) \ S`. When `S` and `T` are disjoint independent sets with
`E_G(S, T) = ∅`, `N_G(T) \ S = N_G(T)` and this matches the definition in Section 2 of the paper. -/
def setSwitch (G : SimpleGraph V) (S T : Finset V) : SimpleGraph V where
  Adj u v :=
    if u ∈ S ∧ v ∈ S then False
    else if u ∈ S then ∃ w ∈ T, G.Adj w v
    else if v ∈ S then ∃ w ∈ T, G.Adj w u
    else G.Adj u v
  symm := ⟨fun u v h ↦ by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, and_self, ↓reduceIte] at h
    · simp only [hu, hv, and_false, ↓reduceIte] at h ⊢
      exact h
    · simp only [hu, hv, false_and, ↓reduceIte] at h ⊢
      exact h
    · simp only [hu, hv, and_false, ↓reduceIte] at h ⊢
      exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u ∈ S
    · simp only [hu, and_self, ↓reduceIte] at h
    · simp only [hu, and_self, ↓reduceIte] at h
      exact G.loopless.irrefl u h⟩

@[simp]
theorem setSwitch_adj {G : SimpleGraph V} {S T : Finset V} {u v : V} :
    (setSwitch G S T).Adj u v ↔
      if u ∈ S ∧ v ∈ S then False
      else if u ∈ S then ∃ w ∈ T, G.Adj w v
      else if v ∈ S then ∃ w ∈ T, G.Adj w u
      else G.Adj u v := by
  rfl

instance instDecidableRelSetSwitchAdj (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    DecidableRel (setSwitch G S T).Adj :=
  fun _ _ ↦ decidable_of_iff _ setSwitch_adj.symm

/-- Single-vertex switching `G_{u → v}`. -/
def vertexSwitch (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  setSwitch G {u} {v}

theorem vertexSwitch_def (G : SimpleGraph V) (u v : V) :
    vertexSwitch G u v = setSwitch G {u} {v} := by
  rfl

end Switching

end Papers.arxiv_2302_04695
