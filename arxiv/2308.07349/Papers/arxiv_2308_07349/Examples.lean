module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peisheng Yu, "On a specific problem of
   partition of graph", arXiv:2308.07349 (v1, 2023-08-14), https://arxiv.org/abs/2308.07349.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2308_07349.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples of c-Small Graphs (`arXiv:2308.07349`, Section 3.1)

This module formalizes Section 3.1 of Peisheng Yu, *On a specific problem of partition of graph*
(`arXiv:2308.07349` `v1`, `main.tex`), proving that star graphs,
complete bipartite graphs, and complete `s`-partite graphs are `c`-small for the stated constants,
connected to `SimpleGraph.IsStar`, `SimpleGraph.IsCompleteBipartite`, and
`SimpleGraph.IsCompleteMultipartite`.

## Main declarations

- `Papers.arxiv_2308_07349.isCSmall_starGraph` and `Papers.arxiv_2308_07349.isCSmall_of_isStar`:
  any finite star graph (`SimpleGraph.starGraph r` or `SimpleGraph.IsStar G`) is `(1 / 2)`-small.
- `Papers.arxiv_2308_07349.isCSmall_completeBipartiteGraph`,
  `Papers.arxiv_2308_07349.isCSmall_of_completeBipartite`, and
  `Papers.arxiv_2308_07349.isCSmall_of_isCompleteBipartite`: any finite complete bipartite graph
  is `(1 / 2)`-small.
- `Papers.arxiv_2308_07349.isCSmall_completeMultipartiteGraph`: for a finite index type `ι` with
  `2 ≤ Fintype.card ι`, `SimpleGraph.completeMultipartiteGraph V` is
  `((Fintype.card ι - 1 : ℝ) / Fintype.card ι)`-small.
- `Papers.arxiv_2308_07349.isCSmall_completeEquipartiteGraph`: for `2 ≤ s`,
  `SimpleGraph.completeEquipartiteGraph s t` is `((s - 1 : ℝ) / s)`-small.
- `Papers.arxiv_2308_07349.isCSmall_of_isCompleteMultipartite`: any finite complete multipartite
  graph whose non-adjacency quotient has `s ≥ 2` parts is `((s - 1 : ℝ) / s)`-small.

## Source correspondence

- `main.tex` Section 3.1:
  - Line 112 (Star graph, `c = 1/2`): `isCSmall_starGraph`, `isCSmall_of_isStar`.
  - Line 114 (Complete bipartite graph, `c = 1/2`): `isCSmall_completeBipartiteGraph`,
    `isCSmall_of_completeBipartite`, `isCSmall_of_isCompleteBipartite`.
  - Line 116 (Complete `s`-partite graph, `c = (s - 1)/s`):
    `isCSmall_completeMultipartiteGraph`, `isCSmall_completeEquipartiteGraph`,
    `isCSmall_of_isCompleteMultipartite`.
-/

public section

namespace Papers.arxiv_2308_07349

open Finset SimpleGraph

/-! ### Star Graphs -/

/-- Every finite star graph `starGraph r` is `(1 / 2)`-small:
`x^t A x = 2 * x r * ∑ v ≠ r, x v ≤ (1 / 2) * (∑ v, x v)^2`. -/
theorem isCSmall_starGraph {V : Type*} [Finite V] [DecidableEq V] (r : V) :
    IsCSmall (starGraph r) (1 / 2) := by
  have := Fintype.ofFinite V
  rw [isCSmall_iff_forall]
  refine ⟨by norm_num, fun x => ?_⟩
  let b : ℝ := ∑ v ∈ Finset.univ.erase r, x v
  have hsum : ∑ v : V, x v = x r + b :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ r)).symm
  have hquad :
      (∑ i : V, ∑ j : V, if (starGraph r).Adj i j then x i * x j else 0) = 2 * x r * b := by
    have hsplit : ∀ i : V,
        (∑ j : V, if (starGraph r).Adj i j then x i * x j else 0) =
          if i = r then x r * b else x i * x r := by
      intro i
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, starGraph_adj, ne_eq, true_or, and_true]
        have hfilt :
            (∑ j : V, if i ≠ j then x i * x j else 0) =
              ∑ j ∈ Finset.univ.erase i, x i * x j := by
          rw [← Finset.sum_filter]
          have hset : Finset.univ.filter (fun j : V => i ≠ j) = Finset.univ.erase i := by
            ext j; simp [ne_comm]
          rw [hset]
        rw [hfilt, ← Finset.mul_sum]
      · simp only [hir, ↓reduceIte, starGraph_adj, ne_eq, false_or]
        rw [Finset.sum_eq_single r]
        · simp [hir]
        · intro j _ hjr
          rw [ite_eq_right_iff]
          intro h
          exact False.elim (hjr h.2)
        · intro hr
          exact False.elim (hr (Finset.mem_univ r))
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase Finset.univ (fun i => if i = r then x r * b else x i * x r)
      (Finset.mem_univ r)]
    simp only [↓reduceIte]
    have hrest :
        (∑ i ∈ Finset.univ.erase r, if i = r then x r * b else x i * x r) = b * x r := by
      calc
        (∑ i ∈ Finset.univ.erase r, if i = r then x r * b else x i * x r)
            = ∑ i ∈ Finset.univ.erase r, x i * x r :=
                Finset.sum_congr rfl fun i hi => by
                  rw [ite_eq_right_iff]
                  intro h
                  exact False.elim (Finset.ne_of_mem_erase hi h)
        _ = (∑ i ∈ Finset.univ.erase r, x i) * x r := (Finset.sum_mul _ _ _).symm
    rw [hrest]
    ring
  rw [hquad, hsum]
  nlinarith [sq_nonneg (x r - b)]

/-- Any finite graph satisfying `SimpleGraph.IsStar` is `(1 / 2)`-small. -/
theorem isCSmall_of_isStar {V : Type*} [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsStar) : IsCSmall G (1 / 2) := by
  classical
  obtain ⟨r, rfl⟩ := hG
  convert isCSmall_starGraph r

/-! ### Complete Bipartite Graphs -/

/-- Complete bipartite graph `completeBipartiteGraph V W` is `(1 / 2)`-small. -/
theorem isCSmall_completeBipartiteGraph (V W : Type*) [Finite V] [Finite W]
    [DecidableRel (completeBipartiteGraph V W).Adj] :
    IsCSmall (completeBipartiteGraph V W) (1 / 2) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  rw [isCSmall_iff_forall]
  refine ⟨by norm_num, fun x => ?_⟩
  let a : ℝ := ∑ v : V, x (Sum.inl v)
  let b : ℝ := ∑ w : W, x (Sum.inr w)
  have hsum : ∑ u : V ⊕ W, x u = a + b := Fintype.sum_sum_type x
  have hquad :
      (∑ u : V ⊕ W, ∑ v : V ⊕ W,
          if (completeBipartiteGraph V W).Adj u v then x u * x v else 0) =
        2 * a * b := by
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type, completeBipartiteGraph_adj]
    have h1 : ∀ v : V,
        (∑ w : V, if (Sum.inl v : V ⊕ W).isLeft ∧ (Sum.inl w : V ⊕ W).isRight ∨
            (Sum.inl v : V ⊕ W).isRight ∧ (Sum.inl w : V ⊕ W).isLeft then
          x (Sum.inl v) * x (Sum.inl w) else 0) = 0 := by
      intro v; simp
    have h2 : ∀ v : V,
        (∑ w : W, if (Sum.inl v : V ⊕ W).isLeft ∧ (Sum.inr w : V ⊕ W).isRight ∨
            (Sum.inl v : V ⊕ W).isRight ∧ (Sum.inr w : V ⊕ W).isLeft then
          x (Sum.inl v) * x (Sum.inr w) else 0) = x (Sum.inl v) * b := by
      intro v; simp [b, Finset.mul_sum]
    have h3 : ∀ w : W,
        (∑ v : V, if (Sum.inr w : V ⊕ W).isLeft ∧ (Sum.inl v : V ⊕ W).isRight ∨
            (Sum.inr w : V ⊕ W).isRight ∧ (Sum.inl v : V ⊕ W).isLeft then
          x (Sum.inr w) * x (Sum.inl v) else 0) = x (Sum.inr w) * a := by
      intro w; simp [a, Finset.mul_sum]
    have h4 : ∀ w : W,
        (∑ w' : W, if (Sum.inr w : V ⊕ W).isLeft ∧ (Sum.inr w' : V ⊕ W).isRight ∨
            (Sum.inr w : V ⊕ W).isRight ∧ (Sum.inr w' : V ⊕ W).isLeft then
          x (Sum.inr w) * x (Sum.inr w') else 0) = 0 := by
      intro w; simp
    simp_rw [h1, h2, h3, h4, add_zero, zero_add, ← Finset.sum_mul]
    change a * b + b * a = 2 * a * b
    ring
  rw [hquad, hsum]
  nlinarith [sq_nonneg (a - b)]

/-- Any finite complete bipartite graph on vertex sets `I, J : Set V` covering `V`
(`G.IsBipartiteWith I J`, `G.IsCompleteBetween I J`, and `I ∪ J = Set.univ`) is `(1 / 2)`-small. -/
theorem isCSmall_of_completeBipartite {V : Type*} [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {I J : Set V} (hbip : G.IsBipartiteWith I J)
    (hcomp : G.IsCompleteBetween I J) (hcov : I ∪ J = Set.univ) :
    IsCSmall G (1 / 2) := by
  classical
  have hbij : G ≃g completeBipartiteGraph I J := by
    let toF : V → I ⊕ J := fun v =>
      if hv : v ∈ I then Sum.inl ⟨v, hv⟩
      else Sum.inr ⟨v, (by
        have hmem : v ∈ I ∪ J := hcov ▸ Set.mem_univ v
        exact hmem.resolve_left hv)⟩
    let invF : I ⊕ J → V := Sum.elim Subtype.val Subtype.val
    refine
      { toFun := toF
        invFun := invF
        left_inv := fun v => by
          dsimp [toF, invF]
          split_ifs <;> rfl
        right_inv := fun p => by
          rcases p with ⟨v, hv⟩ | ⟨w, hw⟩
          · simp [toF, invF, hv]
          · have hwnI : w ∉ I := Set.disjoint_right.mp hbip.disjoint hw
            simp [toF, invF, hwnI]
        map_rel_iff' := fun {u v} => by
          dsimp [toF]
          by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
          · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isLeft_inl]
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
            · intro hadj
              rcases hbip.mem_of_adj hadj with ⟨_, hvJ⟩ | ⟨huJ, _⟩
              · exact False.elim (Set.disjoint_left.mp hbip.disjoint hv hvJ)
              · exact False.elim (Set.disjoint_left.mp hbip.disjoint hu huJ)
          · have hvJ : v ∈ J := (hcov ▸ Set.mem_univ v).resolve_left hv
            simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isLeft_inl,
              Sum.isRight_inr, and_self, true_or, true_iff]
            exact hcomp hu hvJ
          · have huJ : u ∈ J := (hcov ▸ Set.mem_univ u).resolve_left hu
            simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isRight_inr,
              Sum.isLeft_inl, and_self, or_true, true_iff]
            exact (hcomp hv huJ).symm
          · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isRight_inr]
            constructor
            · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
            · intro hadj
              rcases hbip.mem_of_adj hadj with ⟨huI, _⟩ | ⟨_, hvI⟩
              · exact False.elim (hu huI)
              · exact False.elim (hv hvI) }
  exact (isCSmall_congr hbij (1 / 2)).mpr (isCSmall_completeBipartiteGraph I J)

/-- Any finite graph satisfying `SimpleGraph.IsCompleteBipartite` is `(1 / 2)`-small. -/
theorem isCSmall_of_isCompleteBipartite {V : Type*} [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsCompleteBipartite) :
    IsCSmall G (1 / 2) := by
  obtain ⟨A, B, _, _, hdisj, hunion, hadj⟩ := hG
  refine isCSmall_of_completeBipartite G ⟨hdisj, fun {u v} huv => (hadj u v).mp huv⟩
    (fun {u} hu {v} hv => (hadj u v).mpr (Or.inl ⟨hu, hv⟩)) hunion

/-! ### Complete Multipartite Graphs -/

/-- For any finite family of vertex parts `V : ι → Type*` with `2 ≤ Fintype.card ι`, the
complete multipartite graph `completeMultipartiteGraph V` is `((s - 1 : ℝ) / s)`-small where
`s = Fintype.card ι`. This formalizes the third example in Section 3.1 (line 116):
`2 * ∑_{I < J} x_I x_J ≤ ((s - 1)/s) * (∑_I x_I)^2`. -/
theorem isCSmall_completeMultipartiteGraph {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, Finite (V i)] [DecidableRel (completeMultipartiteGraph V).Adj]
    (hs : 2 ≤ Fintype.card ι) :
    IsCSmall (completeMultipartiteGraph V) (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) := by
  classical
  have : ∀ i, Fintype (V i) := fun i => Fintype.ofFinite (V i)
  set s : ℕ := Fintype.card ι
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (by norm_num) hs
  have hc_pos : 0 < ((s : ℝ) - 1) / s := by
    have : (1 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (by norm_num) hs
    exact div_pos (sub_pos.mpr this) hs_pos
  rw [isCSmall_iff_forall]
  refine ⟨hc_pos, fun x => ?_⟩
  let y : ι → ℝ := fun i => ∑ v : V i, x ⟨i, v⟩
  have hsum : (∑ u : Σ i, V i, x u) = ∑ i : ι, y i := Fintype.sum_sigma x
  have hquad :
      (∑ u : Σ i, V i, ∑ w : Σ j, V j,
          if (completeMultipartiteGraph V).Adj u w then x u * x w else 0) =
        (∑ i : ι, y i) ^ 2 - ∑ i : ι, y i ^ 2 := by
    have hsplit : ∀ i : ι,
        (∑ v : V i, ∑ w : Σ j, V j,
            if (completeMultipartiteGraph V).Adj ⟨i, v⟩ w then x ⟨i, v⟩ * x w else 0) =
          y i * ((∑ j : ι, y j) - y i) := by
      intro i
      have hinner : ∀ v : V i,
          (∑ w : Σ j, V j,
              if (completeMultipartiteGraph V).Adj ⟨i, v⟩ w then x ⟨i, v⟩ * x w else 0) =
            x ⟨i, v⟩ * ((∑ j : ι, y j) - y i) := by
        intro v
        rw [Fintype.sum_sigma]
        have hstep :
            (∑ j : ι, ∑ w : V j,
                if (completeMultipartiteGraph V).Adj ⟨i, v⟩ ⟨j, w⟩ then
                  x ⟨i, v⟩ * x ⟨j, w⟩ else 0) =
              ∑ j : ι, if i ≠ j then x ⟨i, v⟩ * y j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · simp [hij, completeMultipartiteGraph, comap_adj]
          · simp [hij, completeMultipartiteGraph, comap_adj, y, Finset.mul_sum]
        rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hcomp :
            (∑ j ∈ Finset.univ.filter (fun j : ι => i ≠ j), x ⟨i, v⟩ * y j) =
              x ⟨i, v⟩ * ((∑ j : ι, y j) - y i) := by
          have hfil : Finset.univ.filter (fun j : ι => i ≠ j) = Finset.univ.erase i := by
            ext j; simp [ne_comm]
          rw [hfil, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        exact hcomp
      simp_rw [hinner, ← Finset.sum_mul]
      rfl
    calc
      ∑ u : Σ i, V i, ∑ w : Σ j, V j,
          (if (completeMultipartiteGraph V).Adj u w then x u * x w else 0)
          = ∑ i : ι, ∑ v : V i, ∑ w : Σ j, V j,
              (if (completeMultipartiteGraph V).Adj ⟨i, v⟩ w then x ⟨i, v⟩ * x w else 0) :=
              Fintype.sum_sigma _
      _ = ∑ i : ι, y i * ((∑ j : ι, y j) - y i) :=
              Finset.sum_congr rfl fun i _ => hsplit i
      _ = ∑ i : ι, (y i * (∑ j : ι, y j) - y i ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : ι, y i) ^ 2 - ∑ i : ι, y i ^ 2 := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rw [hquad, hsum]
  have hcs : (∑ i : ι, y i) ^ 2 ≤ s * ∑ i : ι, y i ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := y)
    simpa [s] using hsq
  have hdiv : (∑ i : ι, y i) ^ 2 / s ≤ ∑ i : ι, y i ^ 2 :=
    (div_le_iff₀ hs_pos).mpr (by simpa [mul_comm] using hcs)
  have hsub :
      (∑ i : ι, y i) ^ 2 - ∑ i : ι, y i ^ 2 ≤
        (∑ i : ι, y i) ^ 2 - (∑ i : ι, y i) ^ 2 / s :=
    sub_le_sub_left hdiv _
  refine hsub.trans_eq ?_
  field_simp [hs_pos.ne']

/-- Complete equipartite graph `completeEquipartiteGraph s t` (`K_s(t)`) is
`((s - 1 : ℝ) / s)`-small for `2 ≤ s`. -/
theorem isCSmall_completeEquipartiteGraph (s t : ℕ) (hs : 2 ≤ s) :
    IsCSmall (completeEquipartiteGraph s t) (((s : ℝ) - 1) / s) := by
  classical
  have : ∀ i : Fin s, Finite (Function.const (Fin s) (Fin t) i) := fun _ =>
    inferInstanceAs (Finite (Fin t))
  have h :=
    isCSmall_completeMultipartiteGraph (Function.const (Fin s) (Fin t)) (by simpa using hs)
  have e := completeEquipartiteGraph.completeMultipartiteGraph (r := s) (t := t)
  have hc :=
    (isCSmall_congr e (((Fintype.card (Fin s) : ℝ) - 1) / Fintype.card (Fin s))).mpr h
  convert hc using 1
  simp

/-- Any finite complete multipartite graph `G` whose non-adjacency equivalence relation has `s ≥ 2`
parts (`s = Nat.card (Quotient h.setoid)`) is `((s - 1 : ℝ) / s)`-small. -/
theorem isCSmall_of_isCompleteMultipartite {V : Type*} [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsCompleteMultipartite)
    (hs : 2 ≤ Nat.card (Quotient h.setoid)) :
    IsCSmall G (((Nat.card (Quotient h.setoid) : ℝ) - 1) / Nat.card (Quotient h.setoid)) := by
  classical
  have : Fintype (Quotient h.setoid) := Fintype.ofFinite _
  have : ∀ c : Quotient h.setoid, Finite {x : V // h.setoid.r c.out x} := fun _ => inferInstance
  have hs' : 2 ≤ Fintype.card (Quotient h.setoid) := by simpa [Nat.card_eq_fintype_card] using hs
  have hmulti := isCSmall_completeMultipartiteGraph
    (fun (c : Quotient h.setoid) => {x : V // h.setoid.r c.out x}) hs'
  have heq := (isCSmall_congr h.iso _).mpr hmulti
  simpa [Nat.card_eq_fintype_card] using heq

end Papers.arxiv_2308_07349
