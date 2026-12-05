module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.UniformCliqueShadow
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
public import Papers.arxiv_2301_05678.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Localized Clique Bounds for Bounded-Degree Uniform Hypergraphs

Formalization of Section 5.2 ("Hypergraphs") of Kirsch and Nir, *A Localized Approach to
Generalized Turán Problems* (`arXiv:2301.05678v2`), proved under standard Lean axioms on canonical
`q`-uniform hypergraphs (`TauCeti.UniformHypergraph q V`).

## Main declarations

* Lovász Kruskal–Katona hypergraph clique bound (`thm:LKK`): `card_cliqueFinset_le_genChoose`,
  `not_forall_card_cliqueFinset_le_genChoose_zero`.
* Localized hypergraph degree and clique parameters: `subsetDegreeParam`, `le_subsetDegreeParam`,
  `sub_sub_one_le_subsetDegreeParam`, `genChoose_subsetDegreeParam_eq`,
  `subsetDegreeParam_unique`, `subsetDegreeParam_unique_of_codegree_pos`,
  `genChoose_eq_zero_of_codegree_eq_zero_of_mem_Icc`, `hypergraphCliqueParam`,
  `le_hypergraphCliqueParam_of_mem_cliqueFinset`, `hypergraphStarAuxWeight`,
  `hypergraphStarWeight`, `hypergraphStarWeight_pos_of_mem_cliqueFinset`,
  `strictAntiOn_hypergraphStarAuxWeight_Ioi`, `strictAntiOn_hypergraphStarAuxWeight`,
  `subsetDegreeParam_toUniformHypergraph_singleton`,
  `hypergraphStarWeight_toUniformHypergraph_eq`.
* Localized hypergraph clique-sum inequality and Steiner-system attainment (`thm:local_kr22`):
  `sum_hypergraphStarWeight_le`, `sum_hypergraphStarWeight_designShadow_eq`,
  `exists_infinite_family_hypergraphStarWeight_eq`,
  `exists_noncomplete_designShadow_hypergraphStarWeight_eq_fin_six`.
* Bounded-codegree hypergraph clique bound of Kirsch–Radcliffe (`thm:kr22`):
  `card_cliqueFinset_le_of_maxCodegree_le`.

## Source correspondence

From `version2.tex` (§5.2 `subsec:hypergraphs`, lines 700–745):
* Theorem 5.7 (`thm:LKK`, lines 705–707): `card_cliqueFinset_le_genChoose`,
  `not_forall_card_cliqueFinset_le_genChoose_zero`.
* Graph specialization remark (lines 709–710): `subsetDegreeParam_toUniformHypergraph_singleton`,
  `hypergraphStarWeight_toUniformHypergraph_eq`.
* Theorem 5.8 (`thm:local_kr22`, lines 711–729): `subsetDegreeParam`, `hypergraphCliqueParam`,
  `hypergraphStarWeight`, `hypergraphStarWeight_pos_of_mem_cliqueFinset`,
  `strictAntiOn_hypergraphStarAuxWeight`, `sum_hypergraphStarWeight_le`,
  `sum_hypergraphStarWeight_designShadow_eq`, `exists_infinite_family_hypergraphStarWeight_eq`,
  `exists_noncomplete_designShadow_hypergraphStarWeight_eq_fin_six`.
* Theorem 5.9 (`thm:kr22`, lines 735–745): `card_cliqueFinset_le_of_maxCodegree_le`.

## Formalization Notes

None. In Theorem 5.7 (`thm:LKK`, line 706), $\mathbb{N} = \mathbb{Z}_{\ge 1}$ (`1 ≤ q`), as
witnessed by `not_forall_card_cliqueFinset_le_genChoose_zero`. In Theorem 5.8 (`thm:local_kr22`,
line 712), when $d(I) \ge 1$ (including every $I \in \binom{T}{i}$ for $T \in \mathcal{K}(H)$),
the equation $d(I) = \binom{x(I) - i}{q - i}$ has a unique real root on all of $\mathbb{R}$
(`subsetDegreeParam_unique_of_codegree_pos`); when $d(I) = 0$ and $1 \le i < q$, every
$z \in [q - i - 1, q - 1]$ satisfies $\binom{z - i}{q - i} = 0$
(`genChoose_eq_zero_of_codegree_eq_zero_of_mem_Icc`), and requiring $x(I) \ge q - 1$
(i.e. $x(I) - i \ge (q - i) - 1$, matching $x(\{v\}) = d(v) + 1 = 1$ when $q = 2$, $i = 1$,
$d(v) = 0$ at line 709) selects the unique canonical parameter `subsetDegreeParam`.
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph

/-! ### 1. Lovász Kruskal–Katona Hypergraph Clique Bound (Theorem 5.7) -/

private lemma natCast_sub_one_eq_sub {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  rw [Nat.cast_sub hk, Nat.cast_one]

private lemma card_cliqueFinset_le_genChoose_of_le {q t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (H : TauCeti.UniformHypergraph q V) {x : ℝ} (hq : 1 ≤ q) (hqt : q ≤ t)
    (hx : (q : ℝ) - 1 ≤ x) (hm : (#H.edges : ℝ) ≤ genChoose x q) :
    (#(H.cliqueFinset t) : ℝ) ≤ genChoose x t := by
  have ht1 : 1 ≤ t := hq.trans hqt
  have hx' : ((q - 1 : ℕ) : ℝ) ≤ x := (natCast_sub_one_eq_sub hq).trans_le hx
  have hm' : (#H.edges : ℝ) ≤ Ring.choose x q := by rwa [genChoose_of_le hx] at hm
  have hstep := H.card_cliqueFinset_le_ite_choose hq hqt hx' hm'
  rw [natCast_sub_one_eq_sub ht1] at hstep
  by_cases hxt : (t : ℝ) - 1 ≤ x
  · rw [genChoose_of_le hxt]
    simpa [hxt] using hstep
  · push Not at hxt
    rw [genChoose_of_lt hxt]
    simpa [not_le.mpr hxt] using hstep

/-- **Lovász Kruskal–Katona Hypergraph Clique Bound**: for integers `1 ≤ q ≤ t`, any finite
`q`-uniform hypergraph `H`, and any real `x ≥ q - 1` with `(#H.edges : ℝ) = genChoose x q`,
`(#(H.cliqueFinset t) : ℝ) ≤ genChoose x t`. -/
theorem card_cliqueFinset_le_genChoose {q t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) {x : ℝ} (hq : 1 ≤ q) (hqt : q ≤ t)
    (hx : (q : ℝ) - 1 ≤ x) (hm : (#H.edges : ℝ) = genChoose x q) :
    (#(H.cliqueFinset t) : ℝ) ≤ genChoose x t :=
  card_cliqueFinset_le_genChoose_of_le H hq hqt hx hm.le

/-- Sharpness of the `1 ≤ q` convention in `card_cliqueFinset_le_genChoose`: at `q = 0`, `t = 1`,
`x = 0`, and `H = TauCeti.UniformHypergraph.complete 0 (Fin 1)`, both `(0 : ℝ) - 1 ≤ 0` and
`(#H.edges : ℝ) = genChoose 0 0` (`1 = 1`) hold while
`(#(H.cliqueFinset 1) : ℝ) = 1 > 0 = genChoose 0 1`. -/
theorem not_forall_card_cliqueFinset_le_genChoose_zero :
    ¬ ∀ (t : ℕ) (x : ℝ) (H : TauCeti.UniformHypergraph 0 (Fin 1)),
      0 ≤ t → ((0 : ℕ) : ℝ) - 1 ≤ x → (#H.edges : ℝ) = genChoose x 0 →
        (#(H.cliqueFinset t) : ℝ) ≤ genChoose x t := by
  intro h
  have hspec := h 1 0 (TauCeti.UniformHypergraph.complete 0 (Fin 1)) (by omega) (by norm_num)
    (by
      rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin,
        show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, genChoose_natCast]
      norm_num)
  rw [TauCeti.UniformHypergraph.card_cliqueFinset_complete, Fintype.card_fin, Nat.choose_self,
    Nat.cast_one, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, genChoose_natCast] at hspec
  norm_num at hspec

/-! ### 2. Localized Hypergraph Parameters and Graph Specialization -/

/-- For a `q`-uniform hypergraph `H`, integer `i < q`, and vertex subset `I`,
`subsetDegreeParam H i hq I` is the unique real `x ≥ q - 1` satisfying
`genChoose (x - i) (q - i) = H.codegree I`. -/
noncomputable def subsetDegreeParam {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (I : Finset V) : ℝ :=
  (existsUnique_genChoose_eq (Nat.sub_pos_of_lt hq) (Nat.cast_nonneg (H.codegree I))).choose +
    (i : ℝ)

/-- Definitional unfolding of `subsetDegreeParam`. -/
theorem subsetDegreeParam_def {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (I : Finset V) :
    subsetDegreeParam H i hq I =
      (existsUnique_genChoose_eq (Nat.sub_pos_of_lt hq)
        (Nat.cast_nonneg (H.codegree I))).choose + (i : ℝ) := by rfl

/-- The canonical threshold lower bound `(q : ℝ) - 1 ≤ subsetDegreeParam H i hq I`. -/
theorem le_subsetDegreeParam {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (I : Finset V) :
    (q : ℝ) - 1 ≤ subsetDegreeParam H i hq I := by
  rw [subsetDegreeParam_def]
  have hspec := (existsUnique_genChoose_eq (Nat.sub_pos_of_lt hq)
    (Nat.cast_nonneg (H.codegree I))).choose_spec.1.1
  linarith [Nat.cast_sub (R := ℝ) hq.le]

/-- Consequently `(q : ℝ) - (i : ℝ) - 1 ≤ subsetDegreeParam H i hq I`. -/
theorem sub_sub_one_le_subsetDegreeParam {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (I : Finset V) :
    (q : ℝ) - (i : ℝ) - 1 ≤ subsetDegreeParam H i hq I := by
  linarith [le_subsetDegreeParam H i hq I, Nat.cast_nonneg (α := ℝ) i]

/-- Defining equation `genChoose (subsetDegreeParam H i hq I - i) (q - i) = H.codegree I`. -/
@[simp, grind =]
theorem genChoose_subsetDegreeParam_eq {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (I : Finset V) :
    genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (q - i) = (H.codegree I : ℝ) := by
  rw [subsetDegreeParam_def, add_sub_cancel_right]
  exact (existsUnique_genChoose_eq (Nat.sub_pos_of_lt hq)
    (Nat.cast_nonneg (H.codegree I))).choose_spec.1.2

/-- Uniqueness of `subsetDegreeParam` on `[q - 1, ∞)`. -/
theorem subsetDegreeParam_unique {q : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph q V} {i : ℕ} {hq : i < q} {I : Finset V} {z : ℝ}
    (hz : (q : ℝ) - 1 ≤ z)
    (hcodeg : genChoose (z - (i : ℝ)) (q - i) = (H.codegree I : ℝ)) :
    z = subsetDegreeParam H i hq I := by
  have hz' : ((q - i : ℕ) : ℝ) - 1 ≤ z - (i : ℝ) := by rw [Nat.cast_sub hq.le]; linarith
  have hx' : ((q - i : ℕ) : ℝ) - 1 ≤ subsetDegreeParam H i hq I - (i : ℝ) := by
    rw [Nat.cast_sub hq.le]; linarith [le_subsetDegreeParam H i hq I]
  have heq := (genChoose_eq_genChoose_iff (Nat.sub_pos_of_lt hq) hz' hx').mp
    (hcodeg.trans (genChoose_subsetDegreeParam_eq H i hq I).symm)
  linarith

/-- Whenever `1 ≤ H.codegree I`, `subsetDegreeParam H i hq I` is the unique root on all of `ℝ`
(with no threshold assumption needed on `z`). -/
theorem subsetDegreeParam_unique_of_codegree_pos {q : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph q V} {i : ℕ} {hq : i < q} {I : Finset V}
    (hpos : 1 ≤ H.codegree I) {z : ℝ}
    (hcodeg : genChoose (z - (i : ℝ)) (q - i) = (H.codegree I : ℝ)) :
    z = subsetDegreeParam H i hq I := by
  have hgt : ((q - i : ℕ) : ℝ) - 1 < z - (i : ℝ) := by
    refine (genChoose_pos_iff (Nat.sub_pos_of_lt hq)).mp ?_
    rw [hcodeg]
    exact_mod_cast hpos
  rw [Nat.cast_sub hq.le] at hgt
  exact subsetDegreeParam_unique (by linarith) hcodeg

/-- When `H.codegree I = 0` and `1 ≤ i < q`, every `z ∈ [q - i - 1, q - 1]` satisfies
`genChoose (z - i) (q - i) = 0 = H.codegree I`, showing why `(q : ℝ) - 1 ≤ x(I)` is the exact
threshold required for uniqueness at codegree `0`. -/
theorem genChoose_eq_zero_of_codegree_eq_zero_of_mem_Icc {q : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph q V} {i : ℕ} (hq : i < q) {I : Finset V}
    (hzero : H.codegree I = 0) {z : ℝ}
    (hz : z ∈ Set.Icc ((q : ℝ) - (i : ℝ) - 1) ((q : ℝ) - 1)) :
    genChoose (z - (i : ℝ)) (q - i) = (H.codegree I : ℝ) := by
  rw [hzero, Nat.cast_zero, genChoose_eq_zero_iff_le (Nat.sub_pos_of_lt hq), Nat.cast_sub hq.le]
  linarith [hz.2]

/-- If `T ∈ H.cliqueFinset t` with `q ≤ t` and `I ∈ T.powersetCard i` (`i < q`), then
`(t - i).choose (q - i) ≤ H.codegree I` and `(t : ℝ) ≤ subsetDegreeParam H i hq I`. -/
theorem le_subsetDegreeParam_of_mem_cliqueFinset {q t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : TauCeti.UniformHypergraph q V} {i : ℕ} (hq : i < q) (hqt : q ≤ t)
    {T I : Finset V} (hT : T ∈ H.cliqueFinset t) (hI : I ∈ T.powersetCard i) :
    (t - i).choose (q - i) ≤ H.codegree I ∧ (t : ℝ) ≤ subsetDegreeParam H i hq I := by
  rcases mem_powersetCard.mp hI with ⟨hIT, hIcard⟩
  rcases TauCeti.UniformHypergraph.mem_cliqueFinset_iff.mp hT with ⟨hTcard, hTedges⟩
  have hfilt_sub : (T.powersetCard q).filter (I ⊆ ·) ⊆ H.edges.filter (I ⊆ ·) :=
    fun e he ↦ mem_filter.mpr ⟨hTedges e (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hcodeg : (t - i).choose (q - i) ≤ H.codegree I := by
    rw [H.codegree_def, ← hTcard, ← hIcard,
      ← card_filter_powersetCard_subset I T q hIT (hIcard ▸ hq.le)]
    exact card_le_card hfilt_sub
  refine ⟨hcodeg, ?_⟩
  have hgen_le : genChoose ((t : ℝ) - (i : ℝ)) (q - i) ≤
      genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (q - i) := by
    rw [← Nat.cast_sub (hq.le.trans hqt), genChoose_natCast, genChoose_subsetDegreeParam_eq]
    exact_mod_cast hcodeg
  have ht_ge : ((q - i : ℕ) : ℝ) - 1 ≤ (t : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub hq.le]
    have : (q : ℝ) ≤ (t : ℝ) := by exact_mod_cast hqt
    linarith
  have hx_ge : ((q - i : ℕ) : ℝ) - 1 ≤ subsetDegreeParam H i hq I - (i : ℝ) := by
    rw [Nat.cast_sub hq.le]
    linarith [le_subsetDegreeParam H i hq I]
  have hsub := (genChoose_le_genChoose_iff (Nat.sub_pos_of_lt hq) ht_ge hx_ge).mp hgen_le
  linarith

/-- The localized clique parameter $x(T) = \max \{x(I) : I \in \binom{T}{i}\}$ when
`T.powersetCard i` is nonempty, and `0` otherwise. -/
noncomputable def hypergraphCliqueParam {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (T : Finset V) : ℝ :=
  if hne : (T.powersetCard i).Nonempty then
    (T.powersetCard i).sup' hne (subsetDegreeParam H i hq)
  else 0

/-- Definitional unfolding of `hypergraphCliqueParam`. -/
theorem hypergraphCliqueParam_def {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (T : Finset V) :
    hypergraphCliqueParam H i hq T =
      if hne : (T.powersetCard i).Nonempty then
        (T.powersetCard i).sup' hne (subsetDegreeParam H i hq)
      else 0 := by rfl

/-- When `T.powersetCard i` is nonempty, `hypergraphCliqueParam` equals `sup'`. -/
theorem hypergraphCliqueParam_of_nonempty {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) {T : Finset V}
    (hne : (T.powersetCard i).Nonempty) :
    hypergraphCliqueParam H i hq T =
      (T.powersetCard i).sup' hne (subsetDegreeParam H i hq) := by
  rw [hypergraphCliqueParam_def]
  split_ifs
  rfl

/-- Every `I ∈ T.powersetCard i` satisfies
`subsetDegreeParam H i hq I ≤ hypergraphCliqueParam H i hq T`. -/
theorem subsetDegreeParam_le_hypergraphCliqueParam {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) {i : ℕ} (hq : i < q) {T I : Finset V}
    (hI : I ∈ T.powersetCard i) :
    subsetDegreeParam H i hq I ≤ hypergraphCliqueParam H i hq T := by
  rw [hypergraphCliqueParam_of_nonempty H i hq ⟨I, hI⟩]
  exact le_sup' (subsetDegreeParam H i hq) hI

/-- Every `t`-clique `T ∈ H.cliqueFinset t` (`i < q ≤ t`) satisfies
`(t : ℝ) ≤ hypergraphCliqueParam H i hq T`. -/
theorem le_hypergraphCliqueParam_of_mem_cliqueFinset {q t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : TauCeti.UniformHypergraph q V} {i : ℕ} (hq : i < q) (hqt : q ≤ t)
    {T : Finset V} (hT : T ∈ H.cliqueFinset t) :
    (t : ℝ) ≤ hypergraphCliqueParam H i hq T := by
  have hTcard : #T = t := (TauCeti.UniformHypergraph.mem_cliqueFinset_iff.mp hT).1
  obtain ⟨I, hIT, hIcard⟩ := exists_subset_card_eq (by omega : i ≤ #T)
  have hImem : I ∈ T.powersetCard i := mem_powersetCard.mpr ⟨hIT, hIcard⟩
  exact (le_subsetDegreeParam_of_mem_cliqueFinset hq hqt hT hImem).2.trans
    (subsetDegreeParam_le_hypergraphCliqueParam H hq hImem)

/-- The auxiliary hypergraph clique weight `1 / genChoose (x - i) (t - i)`. -/
noncomputable def hypergraphStarAuxWeight (t i : ℕ) (x : ℝ) : ℝ :=
  1 / genChoose (x - (i : ℝ)) (t - i)

/-- Definitional unfolding of `hypergraphStarAuxWeight`. -/
theorem hypergraphStarAuxWeight_def (t i : ℕ) (x : ℝ) :
    hypergraphStarAuxWeight t i x = 1 / genChoose (x - (i : ℝ)) (t - i) := by rfl

/-- The localized hypergraph clique weight $s(T) = 1 / \binom{x(T) - i}{t - i}$. -/
noncomputable def hypergraphStarWeight {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (t : ℕ) (T : Finset V) : ℝ :=
  hypergraphStarAuxWeight t i (hypergraphCliqueParam H i hq T)

/-- Definitional unfolding of `hypergraphStarWeight`. -/
theorem hypergraphStarWeight_def {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (t : ℕ) (T : Finset V) :
    hypergraphStarWeight H i hq t T =
      hypergraphStarAuxWeight t i (hypergraphCliqueParam H i hq T) := by rfl

/-- Explicit reciprocal form of `hypergraphStarWeight`. -/
theorem hypergraphStarWeight_eq_div {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (t : ℕ) (T : Finset V) :
    hypergraphStarWeight H i hq t T =
      1 / genChoose (hypergraphCliqueParam H i hq T - (i : ℝ)) (t - i) := by rfl

/-- For `i ≤ t` and `(t : ℝ) - 1 < x`, `0 < genChoose (x - i) (t - i)` and
`0 < hypergraphStarAuxWeight t i x`. -/
theorem hypergraphStarAuxWeight_pos {t i : ℕ} {x : ℝ} (hit : i ≤ t) (hx : (t : ℝ) - 1 < x) :
    0 < genChoose (x - (i : ℝ)) (t - i) ∧ 0 < hypergraphStarAuxWeight t i x := by
  have hden : 0 < genChoose (x - (i : ℝ)) (t - i) := by
    rcases eq_or_lt_of_le hit with rfl | hlt
    · rw [Nat.sub_self, genChoose_zero_right_of_neg_one_le (by linarith)]
      exact zero_lt_one
    · refine (genChoose_pos_iff (Nat.sub_pos_of_lt hlt)).mpr ?_
      rw [Nat.cast_sub hit]
      linarith
  exact ⟨hden, by rw [hypergraphStarAuxWeight_def]; exact one_div_pos.mpr hden⟩

/-- Well-definedness and positivity of `hypergraphStarWeight` on every `t`-clique
`T ∈ H.cliqueFinset t` (`i < q ≤ t`). -/
theorem hypergraphStarWeight_pos_of_mem_cliqueFinset {q t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : TauCeti.UniformHypergraph q V} {i : ℕ} (hq : i < q) (hqt : q ≤ t)
    {T : Finset V} (hT : T ∈ H.cliqueFinset t) :
    0 < genChoose (hypergraphCliqueParam H i hq T - (i : ℝ)) (t - i) ∧
      0 < hypergraphStarWeight H i hq t T :=
  hypergraphStarAuxWeight_pos (hq.le.trans hqt)
    (by linarith [le_hypergraphCliqueParam_of_mem_cliqueFinset hq hqt hT])

/-- For `i < t`, `hypergraphStarAuxWeight t i` is strictly decreasing on `(t - 1, ∞)`. -/
theorem strictAntiOn_hypergraphStarAuxWeight_Ioi {t i : ℕ} (hit : i < t) :
    StrictAntiOn (hypergraphStarAuxWeight t i) (Set.Ioi ((t : ℝ) - 1)) := by
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  rw [hypergraphStarAuxWeight_def, hypergraphStarAuxWeight_def]
  have ha_pos := (hypergraphStarAuxWeight_pos hit.le ha).1
  have ha_ge : ((t - i : ℕ) : ℝ) - 1 ≤ a - (i : ℝ) := by rw [Nat.cast_sub hit.le]; linarith
  have hb_ge : ((t - i : ℕ) : ℝ) - 1 ≤ b - (i : ℝ) := by rw [Nat.cast_sub hit.le]; linarith
  have hlt := strictMonoOn_genChoose (Nat.sub_pos_of_lt hit)
    (Set.mem_Ici.mpr ha_ge) (Set.mem_Ici.mpr hb_ge) (by linarith : a - (i : ℝ) < b - (i : ℝ))
  exact one_div_lt_one_div_of_lt ha_pos hlt

/-- For `i < t`, `hypergraphStarAuxWeight t i` is strictly decreasing on `[t, ∞)` (containing
all values `x(T)` for `T ∈ H.cliqueFinset t`). -/
theorem strictAntiOn_hypergraphStarAuxWeight {t i : ℕ} (hit : i < t) :
    StrictAntiOn (hypergraphStarAuxWeight t i) (Set.Ici (t : ℝ)) :=
  (strictAntiOn_hypergraphStarAuxWeight_Ioi hit).mono fun _ hx ↦
    Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])

private lemma codegree_singleton_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toUniformHypergraph.codegree {v} = G.degree v := by
  rw [G.toUniformHypergraph.codegree_def, ← G.card_neighborFinset_eq_degree]
  have heq : G.toUniformHypergraph.edges.filter ({v} ⊆ ·) =
      (G.neighborFinset v).image (fun w ↦ ({v, w} : Finset V)) := by
    ext e
    simp only [mem_filter, singleton_subset_iff, mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨he, hv⟩
      have he2 : #e = 2 := G.toUniformHypergraph.edge_card e he
      obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp he2
      rcases mem_insert.mp hv with rfl | hvb
      · exact ⟨b, SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he, rfl⟩
      · have hvb' : v = b := mem_singleton.mp hvb
        subst hvb'
        rw [pair_comm] at he ⊢
        exact ⟨a, SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he, rfl⟩
    · rintro ⟨w, hvw, rfl⟩
      exact ⟨SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hvw, mem_insert_self v {w}⟩
  rw [heq]
  refine card_image_of_injOn fun w₁ hw₁ w₂ _ hpair ↦ ?_
  have hne₁ : v ≠ w₁ := G.ne_of_adj ((G.mem_neighborFinset v w₁).mp hw₁)
  have hmem : w₁ ∈ ({v, w₂} : Finset V) :=
    hpair ▸ mem_insert_of_mem (mem_singleton_self w₁)
  exact (mem_insert.mp hmem).resolve_left hne₁.symm |> mem_singleton.mp

/-- Simple-graph specialization (`q = 2`, `i = 1`): for any finite simple graph `G` and vertex
`v`, `subsetDegreeParam G.toUniformHypergraph 1 (by omega) {v} = (G.degree v : ℝ) + 1`. -/
theorem subsetDegreeParam_toUniformHypergraph_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    subsetDegreeParam G.toUniformHypergraph 1 (by omega) {v} = (G.degree v : ℝ) + 1 := by
  symm
  refine subsetDegreeParam_unique (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.degree v)])
    ?_
  rw [codegree_singleton_toUniformHypergraph, Nat.cast_one, add_sub_cancel_right,
    show 2 - 1 = 1 by omega, genChoose_natCast, Nat.choose_one_right]

/-- Simple-graph specialization (`q = 2`, `i = 1`): for any finite simple graph `G`, `1 ≤ t`, and
nonempty `T : Finset V`, `hypergraphStarWeight G.toUniformHypergraph 1 (by omega) t T` agrees with
the localized star weight `1 / (((T.sup fun v ↦ G.degree v).choose (t - 1)) : ℝ)`. -/
theorem hypergraphStarWeight_toUniformHypergraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} {T : Finset V} (hT : T.Nonempty) :
    hypergraphStarWeight G.toUniformHypergraph 1 (by omega) t T =
      1 / ((T.sup (fun v ↦ G.degree v)).choose (t - 1) : ℝ) := by
  have hp_eq : T.powersetCard 1 = T.image ({·}) := by
    ext I
    rw [mem_powersetCard, mem_image]
    refine ⟨fun ⟨hIT, hc⟩ ↦ ?_,
      fun ⟨v, hv, hEq⟩ ↦ hEq ▸ ⟨singleton_subset_iff.mpr hv, card_singleton v⟩⟩
    obtain ⟨v, rfl⟩ := card_eq_one.mp hc
    exact ⟨v, singleton_subset_iff.mp hIT, rfl⟩
  let d : ℕ := T.sup (fun v ↦ G.degree v)
  have hne_p : (T.powersetCard 1).Nonempty := hp_eq ▸ hT.image _
  have hparam : hypergraphCliqueParam G.toUniformHypergraph 1 (by omega) T = (d : ℝ) + 1 := by
    rw [hypergraphCliqueParam_of_nonempty _ _ _ hne_p]
    refine le_antisymm (sup'_le hne_p _ fun I hI ↦ ?_) ?_
    · rcases mem_image.mp (hp_eq ▸ hI) with ⟨v, hv, rfl⟩
      rw [subsetDegreeParam_toUniformHypergraph_singleton]
      have hle : G.degree v ≤ d := Finset.le_sup (f := fun u : V ↦ G.degree u) hv
      have hle' : (G.degree v : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle
      linarith
    · obtain ⟨v₀, hv₀, hsup⟩ := Finset.exists_mem_eq_sup T hT (fun u : V ↦ G.degree u)
      have hv₀_mem : ({v₀} : Finset V) ∈ T.powersetCard 1 :=
        hp_eq ▸ mem_image_of_mem _ hv₀
      have hle := le_sup' (subsetDegreeParam G.toUniformHypergraph 1 (by omega)) hv₀_mem
      rw [subsetDegreeParam_toUniformHypergraph_singleton] at hle
      have hd_eq : d = G.degree v₀ := hsup
      rwa [← hd_eq] at hle
  rw [hypergraphStarWeight_eq_div, hparam, Nat.cast_one, add_sub_cancel_right, genChoose_natCast]

/-! ### 3. Localized Hypergraph Clique-Sum Bound and Steiner Attainment (Theorem 5.8) -/

/-- **Localized Uniform Hypergraph Clique-Sum Bound**: for integers `1 ≤ i < q ≤ t` and any
finite `q`-uniform hypergraph `H` on `V`, `∑ hypergraphStarWeight ≤ (card V).choose i /
t.choose i`. -/
theorem sum_hypergraphStarWeight_le {i q t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (hi : 1 ≤ i) (hq : i < q) (hqt : q ≤ t) :
    ∑ T ∈ H.cliqueFinset t, hypergraphStarWeight H i hq t T ≤
      ((Fintype.card V).choose i : ℝ) / (t.choose i : ℝ) := by
  have _ := hi
  have hit : i < t := lt_of_lt_of_le hq hqt
  have hti_pos : (0 : ℝ) < (t.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hit.le)
  rw [le_div_iff₀' hti_pos]
  have hdouble : (t.choose i : ℝ) * ∑ T ∈ H.cliqueFinset t, hypergraphStarWeight H i hq t T =
      ∑ I ∈ (univ : Finset V).powersetCard i,
        ∑ T ∈ (H.cliqueFinset t).filter (I ⊆ ·), hypergraphStarWeight H i hq t T := by
    rw [Finset.mul_sum]
    have hterm : ∀ T ∈ H.cliqueFinset t,
        (t.choose i : ℝ) * hypergraphStarWeight H i hq t T =
          ∑ I ∈ (univ : Finset V).powersetCard i,
            if I ⊆ T then hypergraphStarWeight H i hq t T else 0 := fun T hT ↦ by
      have hfilt : ((univ : Finset V).powersetCard i).filter (· ⊆ T) = T.powersetCard i := by
        ext I; simp [mem_powersetCard, and_comm]
      rw [← sum_filter, hfilt, sum_const, card_powersetCard,
        (TauCeti.UniformHypergraph.mem_cliqueFinset_iff.mp hT).1, nsmul_eq_mul]
    rw [sum_congr rfl hterm, sum_comm]
    exact sum_congr rfl fun I _ ↦ (sum_filter _ _).symm
  rw [hdouble]
  have hinner : ∀ I ∈ (univ : Finset V).powersetCard i,
      ∑ T ∈ (H.cliqueFinset t).filter (I ⊆ ·), hypergraphStarWeight H i hq t T ≤ 1 := by
    intro I hI
    have hIcard : #I = i := (mem_powersetCard.mp hI).2
    by_cases hne : ((H.cliqueFinset t).filter (I ⊆ ·)).Nonempty
    · obtain ⟨T₀, hT₀⟩ := hne
      rcases mem_filter.mp hT₀ with ⟨hT₀cl, hIT₀⟩
      have hI_T₀ : I ∈ T₀.powersetCard i := mem_powersetCard.mpr ⟨hIT₀, hIcard⟩
      have ht_le_xI : (t : ℝ) ≤ subsetDegreeParam H i hq I :=
        (le_subsetDegreeParam_of_mem_cliqueFinset hq hqt hT₀cl hI_T₀).2
      have hden_pos : 0 < genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - i) :=
        (hypergraphStarAuxWeight_pos hit.le (by linarith)).1
      have hterm_le : ∀ T ∈ (H.cliqueFinset t).filter (I ⊆ ·),
          hypergraphStarWeight H i hq t T ≤
            1 / genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - i) := fun T hT ↦ by
        rcases mem_filter.mp hT with ⟨_, hIT⟩
        have hI_T : I ∈ T.powersetCard i := mem_powersetCard.mpr ⟨hIT, hIcard⟩
        have hxI_le_xT := subsetDegreeParam_le_hypergraphCliqueParam H hq hI_T
        rw [hypergraphStarWeight_def, ← hypergraphStarAuxWeight_def]
        exact (strictAntiOn_hypergraphStarAuxWeight hit).antitoneOn
          (Set.mem_Ici.mpr ht_le_xI) (Set.mem_Ici.mpr (ht_le_xI.trans hxI_le_xT)) hxI_le_xT
      have hcard_link : (#((H.cliqueFinset t).filter (I ⊆ ·)) : ℝ) ≤
          genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - i) := by
        have hle1 : (#((H.cliqueFinset t).filter (I ⊆ ·)) : ℝ) ≤
            (#((H.subsetLink I).cliqueFinset (t - #I)) : ℝ) := by
          exact_mod_cast H.card_cliqueFinset_filter_subset_le_subsetLink (hIcard ▸ hq.le) t
        have hle2 : (#((H.subsetLink I).cliqueFinset (t - #I)) : ℝ) ≤
            genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - #I) := by
          refine card_cliqueFinset_le_genChoose (H.subsetLink I)
            (by omega : 1 ≤ q - #I) (by omega : q - #I ≤ t - #I)
            (by rw [hIcard, Nat.cast_sub hq.le]; linarith [le_subsetDegreeParam H i hq I]) ?_
          rw [H.card_edges_subsetLink_eq_codegree I, hIcard, genChoose_subsetDegreeParam_eq]
        exact (hle1.trans hle2).trans_eq (by rw [hIcard])
      calc ∑ T ∈ (H.cliqueFinset t).filter (I ⊆ ·), hypergraphStarWeight H i hq t T
          ≤ ∑ _T ∈ (H.cliqueFinset t).filter (I ⊆ ·),
              (1 / genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - i)) :=
            sum_le_sum hterm_le
        _ = (#((H.cliqueFinset t).filter (I ⊆ ·)) : ℝ) /
              genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - i) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - i) /
              genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (t - i) :=
            div_le_div_of_nonneg_right hcard_link hden_pos.le
        _ = 1 := div_self hden_pos.ne'
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      exact zero_le_one
  calc ∑ I ∈ (univ : Finset V).powersetCard i,
        ∑ T ∈ (H.cliqueFinset t).filter (I ⊆ ·), hypergraphStarWeight H i hq t T
      ≤ ∑ _I ∈ (univ : Finset V).powersetCard i, (1 : ℝ) := sum_le_sum hinner
    _ = ((Fintype.card V).choose i : ℝ) := by simp

/-- **Steiner-System Design-Shadow Attainment**: for integers `1 ≤ i < q ≤ t ≤ r` and any
`i`-`(n, r, 1)`-design `B` on `V`, `TauCeti.UniformHypergraph.designShadow q B` achieves equality
in `sum_hypergraphStarWeight_le`:
`∑ T ∈ (designShadow q B).cliqueFinset t, hypergraphStarWeight ... = n.choose i / t.choose i`. -/
theorem sum_hypergraphStarWeight_designShadow_eq {i q t r n : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {B : Finset (Finset V)} (hi : 1 ≤ i) (hq : i < q) (hqt : q ≤ t)
    (htr : t ≤ r) (hB : B.IsTDesign i n r 1) :
    ∑ T ∈ (TauCeti.UniformHypergraph.designShadow q B).cliqueFinset t,
        hypergraphStarWeight (TauCeti.UniformHypergraph.designShadow q B) i hq t T =
      (n.choose i : ℝ) / (t.choose i : ℝ) := by
  have _ := hi
  let H := TauCeti.UniformHypergraph.designShadow q B
  have hxI : ∀ {I : Finset V}, #I = i → subsetDegreeParam H i hq I = (r : ℝ) := fun {I} hI ↦ by
    symm
    refine subsetDegreeParam_unique (by
      have : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqt.trans htr
      linarith) ?_
    rw [show H.codegree I = (r - i).choose (q - i) from
      TauCeti.UniformHypergraph.codegree_designShadow_of_isTDesign_one hB hq.le hI,
      ← Nat.cast_sub (hq.le.trans (hqt.trans htr)), genChoose_natCast]
  have hwT : ∀ T ∈ H.cliqueFinset t,
      hypergraphStarWeight H i hq t T = 1 / ((r - i).choose (t - i) : ℝ) := fun T hT ↦ by
    have hTcard : #T = t := (TauCeti.UniformHypergraph.mem_cliqueFinset_iff.mp hT).1
    obtain ⟨I₀, hI₀T, hI₀c⟩ := exists_subset_card_eq (by omega : i ≤ #T)
    have hne : (T.powersetCard i).Nonempty := ⟨I₀, mem_powersetCard.mpr ⟨hI₀T, hI₀c⟩⟩
    have hxT : hypergraphCliqueParam H i hq T = (r : ℝ) := by
      rw [hypergraphCliqueParam_of_nonempty H i hq hne]
      refine le_antisymm
        (sup'_le hne _ fun I hI ↦ (hxI (mem_powersetCard.mp hI).2).le)
        ((hxI hI₀c).symm.trans_le (le_sup' (subsetDegreeParam H i hq)
          (mem_powersetCard.mpr ⟨hI₀T, hI₀c⟩)))
    rw [hypergraphStarWeight_eq_div, hxT, ← Nat.cast_sub ((hq.le.trans hqt).trans htr),
      genChoose_natCast]
  rw [sum_congr rfl hwT, sum_const, nsmul_eq_mul,
    show (#(H.cliqueFinset t) : ℝ) = (n.choose i : ℝ) / (r.choose i : ℝ) * (r.choose t : ℝ) from
      TauCeti.UniformHypergraph.cast_card_cliqueFinset_designShadow_of_isTDesign_one
        hB hq hqt (by omega : i ≤ r)]
  have habs := genChoose_mul_genChoose_sub (r : ℝ) (hq.le.trans hqt)
  rw [genChoose_natCast, ← Nat.cast_sub ((hq.le.trans hqt).trans htr), genChoose_natCast,
    genChoose_natCast] at habs
  have hri : (r.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hrti : ((r - i).choose (t - i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le_sub_right htr i)).ne'
  have hti : (t.choose i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hq.le.trans hqt)).ne'
  field_simp
  nlinarith [habs]

/-- **Infinite Family Achieving Localized Hypergraph Equality**: for all `1 ≤ i < q ≤ t` and
every bound `m : ℕ`, there exist `n ≥ m` and `H : TauCeti.UniformHypergraph q (Fin n)` with
`(H.cliqueFinset t).Nonempty` achieving equality
`∑ T ∈ H.cliqueFinset t, hypergraphStarWeight H i hq t T = n.choose i / t.choose i`. -/
theorem exists_infinite_family_hypergraphStarWeight_eq {i q t : ℕ} (hi : 1 ≤ i) (hq : i < q)
    (hqt : q ≤ t) (m : ℕ) :
    ∃ (n : ℕ) (H : TauCeti.UniformHypergraph q (Fin n)),
      m ≤ n ∧ (H.cliqueFinset t).Nonempty ∧
        ∑ T ∈ H.cliqueFinset t, hypergraphStarWeight H i hq t T =
          (n.choose i : ℝ) / (t.choose i : ℝ) := by
  let n := max m t
  have htn : t ≤ n := le_max_right m t
  let B : Finset (Finset (Fin n)) := {univ}
  have hB : B.IsTDesign i n n 1 := by
    rw [Finset.isTDesign_iff]
    refine ⟨Fintype.card_fin n, Nat.zero_lt_one, fun β hβ ↦ by simp [B] at hβ; simp [hβ],
      fun T _ ↦ ?_⟩
    have hfilt : B.filter (T ⊆ ·) = {univ} := by
      ext β
      simp only [B, mem_filter, mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ subset_univ T⟩⟩
    rw [hfilt, card_singleton]
  refine ⟨n, TauCeti.UniformHypergraph.designShadow q B, le_max_left m t, ?_,
    sum_hypergraphStarWeight_designShadow_eq hi hq hqt htn hB⟩
  rw [← Finset.card_pos]
  have hmul := TauCeti.UniformHypergraph.card_cliqueFinset_designShadow_of_isTDesign_one
    hB hq hqt
  have hpos : 0 < n.choose i * n.choose t :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos htn)
  rw [← hmul] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- Non-complete Steiner-system equality witness on `Fin 6`: for `i = 1`, `q = 2`, `t = 3`, and
`B = {{0, 1, 2}, {3, 4, 5}}`, `designShadow 2 B` is sparser than `complete 2 (Fin 6)` yet has `2`
triangles and achieves equality `∑ hypergraphStarWeight = 6.choose 1 / 3.choose 1`. -/
theorem exists_noncomplete_designShadow_hypergraphStarWeight_eq_fin_six :
    ∃ B : Finset (Finset (Fin 6)),
      B.IsTDesign 1 6 3 1 ∧
        TauCeti.UniformHypergraph.designShadow 2 B ≠
          TauCeti.UniformHypergraph.complete 2 (Fin 6) ∧
        ((TauCeti.UniformHypergraph.designShadow 2 B).cliqueFinset 3).Nonempty ∧
        ∑ T ∈ (TauCeti.UniformHypergraph.designShadow 2 B).cliqueFinset 3,
            hypergraphStarWeight (TauCeti.UniformHypergraph.designShadow 2 B) 1 (by omega) 3 T =
          (Nat.choose 6 1 : ℝ) / (Nat.choose 3 1 : ℝ) := by
  let B : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}
  have hB : B.IsTDesign 1 6 3 1 := by
    rw [Finset.isTDesign_iff]
    refine ⟨Fintype.card_fin 6, Nat.zero_lt_one, by decide, fun T hT ↦ ?_⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp hT
    fin_cases x <;> decide
  refine ⟨B, hB, ?_, ?_,
    sum_hypergraphStarWeight_designShadow_eq (by omega) (by omega) (by omega) le_rfl hB⟩
  · intro heq
    have hnot : ({0, 3} : Finset (Fin 6)) ∉
        (TauCeti.UniformHypergraph.designShadow 2 B).edges := by
      rw [TauCeti.UniformHypergraph.mem_edges_designShadow_iff]
      rintro ⟨_, β, hβ, hsub⟩
      simp only [B, mem_insert, mem_singleton] at hβ
      rcases hβ with rfl | rfl
      · exact absurd (hsub (mem_insert_of_mem (mem_singleton_self 3))) (by decide)
      · exact absurd (hsub (mem_insert_self 0 {3})) (by decide)
    have hmem : ({0, 3} : Finset (Fin 6)) ∈
        (TauCeti.UniformHypergraph.complete 2 (Fin 6)).edges :=
      TauCeti.UniformHypergraph.mem_edges_complete.mpr (by decide)
    exact hnot (heq ▸ hmem)
  · refine ⟨{0, 1, 2}, ?_⟩
    rw [TauCeti.UniformHypergraph.cliqueFinset_designShadow_of_isTDesign_one hB
      (by omega) (by omega), mem_biUnion]
    exact ⟨{0, 1, 2}, by simp [B], mem_powersetCard.mpr ⟨Subset.rfl, by decide⟩⟩

/-! ### 4. Bounded-Codegree Hypergraph Clique Bound of Kirsch–Radcliffe (Theorem 5.9) -/

/-- Under a maximum `i`-codegree bound `(H.maxCodegree i : ℝ) ≤ genChoose (x - i) (q - i)` with
`x ≥ q - 1`, every `T ∈ H.cliqueFinset t` (`i < q ≤ t`) satisfies
`hypergraphCliqueParam H i hq T ≤ x`. -/
theorem hypergraphCliqueParam_le_of_maxCodegree_le {i q t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (H : TauCeti.UniformHypergraph q V) {x : ℝ} (hq : i < q) (hqt : q ≤ t)
    (hx : (q : ℝ) - 1 ≤ x) (hdeg : (H.maxCodegree i : ℝ) ≤ genChoose (x - (i : ℝ)) (q - i))
    {T : Finset V} (hT : T ∈ H.cliqueFinset t) :
    hypergraphCliqueParam H i hq T ≤ x := by
  have _ := hqt
  have hTcard : #T = t := (TauCeti.UniformHypergraph.mem_cliqueFinset_iff.mp hT).1
  obtain ⟨I₀, hI₀T, hI₀c⟩ := exists_subset_card_eq (by omega : i ≤ #T)
  have hne : (T.powersetCard i).Nonempty := ⟨I₀, mem_powersetCard.mpr ⟨hI₀T, hI₀c⟩⟩
  rw [hypergraphCliqueParam_of_nonempty H i hq hne]
  refine sup'_le hne _ fun I hI ↦ ?_
  have hgen : genChoose (subsetDegreeParam H i hq I - (i : ℝ)) (q - i) ≤
      genChoose (x - (i : ℝ)) (q - i) := by
    rw [genChoose_subsetDegreeParam_eq]
    exact (Nat.cast_le.mpr (H.codegree_le_maxCodegree (mem_powersetCard.mp hI).2)).trans hdeg
  have h1 : ((q - i : ℕ) : ℝ) - 1 ≤ subsetDegreeParam H i hq I - (i : ℝ) := by
    rw [Nat.cast_sub hq.le]; linarith [le_subsetDegreeParam H i hq I]
  have h2 : ((q - i : ℕ) : ℝ) - 1 ≤ x - (i : ℝ) := by rw [Nat.cast_sub hq.le]; linarith
  linarith [(genChoose_le_genChoose_iff (Nat.sub_pos_of_lt hq) h1 h2).mp hgen]

/-- **Kirsch–Radcliffe Bounded-Codegree Clique Bound**: for integers `1 ≤ i < q ≤ t`, any finite
`q`-uniform hypergraph `H`, and any real `x ≥ q` with
`(H.maxCodegree i : ℝ) ≤ genChoose (x - i) (q - i)`,
`(#(H.cliqueFinset t) : ℝ) ≤ ((Fintype.card V).choose i : ℝ) / genChoose x i * genChoose x t`. -/
theorem card_cliqueFinset_le_of_maxCodegree_le {i q t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (H : TauCeti.UniformHypergraph q V) {x : ℝ} (hi : 1 ≤ i) (hq : i < q)
    (hqt : q ≤ t) (hx : (q : ℝ) ≤ x)
    (hdeg : (H.maxCodegree i : ℝ) ≤ genChoose (x - (i : ℝ)) (q - i)) :
    (#(H.cliqueFinset t) : ℝ) ≤
      ((Fintype.card V).choose i : ℝ) / genChoose x i * genChoose x t := by
  have hxT_le : ∀ T ∈ H.cliqueFinset t, hypergraphCliqueParam H i hq T ≤ x :=
    fun _ hT ↦ hypergraphCliqueParam_le_of_maxCodegree_le H hq hqt (by linarith) hdeg hT
  by_cases hne : (H.cliqueFinset t).Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    have htx : (t : ℝ) ≤ x :=
      (le_hypergraphCliqueParam_of_mem_cliqueFinset hq hqt hT₀).trans (hxT_le T₀ hT₀)
    have hit : i < t := lt_of_lt_of_le hq hqt
    have hden_pos : 0 < genChoose (x - (i : ℝ)) (t - i) :=
      (hypergraphStarAuxWeight_pos hit.le (by linarith)).1
    have hxi_pos : 0 < genChoose x i := (genChoose_pos_iff hi).mpr (by
      have : (i : ℝ) < (q : ℝ) := by exact_mod_cast hq
      linarith)
    have hti_pos : (0 : ℝ) < (t.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hit.le)
    have hlow : ∀ T ∈ H.cliqueFinset t,
        1 / genChoose (x - (i : ℝ)) (t - i) ≤ hypergraphStarWeight H i hq t T := fun T hT ↦ by
      have htT := le_hypergraphCliqueParam_of_mem_cliqueFinset hq hqt hT
      exact (strictAntiOn_hypergraphStarAuxWeight hit).antitoneOn
        (Set.mem_Ici.mpr htT) (Set.mem_Ici.mpr htx) (hxT_le T hT)
    have hsum_le : (#(H.cliqueFinset t) : ℝ) / genChoose (x - (i : ℝ)) (t - i) ≤
        ((Fintype.card V).choose i : ℝ) / (t.choose i : ℝ) := by
      calc (#(H.cliqueFinset t) : ℝ) / genChoose (x - (i : ℝ)) (t - i)
          = ∑ _T ∈ H.cliqueFinset t, (1 / genChoose (x - (i : ℝ)) (t - i)) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ T ∈ H.cliqueFinset t, hypergraphStarWeight H i hq t T := sum_le_sum hlow
        _ ≤ ((Fintype.card V).choose i : ℝ) / (t.choose i : ℝ) :=
            sum_hypergraphStarWeight_le H hi hq hqt
    have hmul_le := (div_le_iff₀ hden_pos).mp hsum_le
    have habs := genChoose_mul_genChoose_sub x hit.le
    have heq_rhs : ((Fintype.card V).choose i : ℝ) / (t.choose i : ℝ) *
        genChoose (x - (i : ℝ)) (t - i) =
        ((Fintype.card V).choose i : ℝ) / genChoose x i * genChoose x t := by
      have hxi_ne := hxi_pos.ne'
      have hti_ne := hti_pos.ne'
      field_simp
      nlinarith [habs]
    exact hmul_le.trans_eq heq_rhs
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (genChoose_nonneg x i))
      (genChoose_nonneg x t)

end Papers.arxiv_2301_05678
