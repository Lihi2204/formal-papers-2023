module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.SimpleGraph.EdgeLift
public import PaperLib.ModelTheory.Counting.ExactClass
public import Papers.arxiv_2309_00991.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forest Ultraproducts and Pseudofiniteness (`arXiv:2309.00991v1`, Section 4.1)

Formalization of Section 4.1 of Darío García & Melissa Robles,
*"Pseudofiniteness and measurability of the everywhere infinite forest"*,
*Journal of Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`),
together with algebraic independence of the nonstandard vertex cardinality $\alpha$ and degree
$\beta$ over $\mathbb{Z}$, verified under standard Lean axioms:

* **Non-ultraproducts of finite acyclic graphs**: Every nonempty finite acyclic graph contains a
  vertex of degree at most $1$; consequently, no ultraproduct of nonempty finite acyclic graphs
  models $\mathcal{T}_\infty$ or is elementarily equivalent to any model of $\mathcal{T}_\infty$.
* **Edge lift and high-girth regular graph families**: Regularity preservation, exact girth
  doubling (`egirth` and `girth`), exponential vertex count $|L[G]| = |G| \cdot (2^{k/2})^{|G|}$,
  and universal construction of finite $d(k)$-regular graphs of girth at least $3 g(k)$ with
  $|H_k| \to \infty$.
* **Ultraproduct graph carrier and Łoś bridges**: Canonical `SimpleGraph` structure
  `ultraproductGraph H U` on `(U : Filter I).Product V` agreeing with `Ultraproduct.structure`,
  high-girth acyclicity, first-order path-distance preservation, and exact agreement of
  `distStructure (ultraproductGraph H U)` with the ultraproduct of `distStructure (H k)`.
* **Pseudofiniteness of $\mathcal{T}_r$ and $\mathcal{T}_\infty$**: Proofs that `T_reg r`,
  `T_reg_inf r`, and `T_infty` (as well as `T_reg_dist r`, `T_reg_inf_dist r`, and `T_infty_dist`
  in $\mathcal{L}'$) are pseudofinite theories, flexibility of monotone unbounded degree/girth
  families, and exact nonstandard neighborhood and universe cardinalities in forest ultraproducts.
* **Algebraic independence of $\alpha$ and $\beta$ over $\mathbb{Z}$**: Moore-bound dominance of
  the lexicographic leading monomial of $p \in \mathbb{Z}[t_1, t_2]$ along any forest
  ultraproduct, positivity characterization of `leadingCoeffLex p`, and injectivity of
  `evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U)`.

## Main declarations

- `exists_degree_le_one_of_finite_isAcyclic`,
  `not_realize_degAtLeastSentence_two_of_finite_isAcyclic`,
  `ultraproduct_not_model_T_infty_of_isAcyclic`,
  `not_elementarilyEquivalent_ultraproduct_of_isAcyclic`
- `edgeLift_regular_and_egirth`, `edgeLift_regular_and_girth`, `card_edgeLift_eq_mul_rpow`,
  `exists_family_regular_high_girth`
- `ultraproductGraph`, `structure_ultraproductGraph`, `ultraproductGraph_adj_cast`,
  `isAcyclic_ultraproductGraph_of_eventually_egirth`,
  `edist_ultraproductGraph_cast_eq_coe_iff`, `distStructure_ultraproductGraph_eq`,
  `infinite_ultraproduct_of_eventually_card_ge`
- `isPseudofiniteTheory_T_reg`, `isPseudofiniteTheory_T_reg_inf`, `isPseudofiniteTheory_T_infty`,
  `isPseudofiniteTheory_T_reg_dist`, `isPseudofiniteTheory_T_reg_inf_dist`,
  `isPseudofiniteTheory_T_infty_dist`
- `isForestUltraproduct_of_monotone_unbounded`, `IsForestUltraproduct.infinite`,
  `IsForestUltraproduct.model_T_infty`, `IsForestUltraproduct.model_T_infty_dist`,
  `nonstdCardGraph_adj_eq_germ`, `nonstdCardGraph_adj_eq_evalNonstdPoly`,
  `nonstdCardDist_one_eq_germ`, `nonstdCardDist_one_eq_evalNonstdPoly`,
  `nonstdCardGraph_top_eq_germ`, `nonstdCardGraph_top_eq_evalNonstdPoly`,
  `nonstdCardDist_top_eq_germ`, `nonstdCardDist_top_eq_evalNonstdPoly`
- `eventually_eval_pos_of_leadingCoeffLex_pos`, `leadingCoeffLex_pos_of_eventually_nonneg`,
  `evalNonstdPoly_eq_zero_iff`, `evalNonstdPoly_injective`

## Source correspondence

- `main.tex` (`arXiv:2309.00991v1`, §4.1 `L945–1046`):
  - Opening remark (`L949–950`): `exists_degree_le_one_of_finite_isAcyclic`,
    `not_realize_degAtLeastSentence_two_of_finite_isAcyclic`,
    `ultraproduct_not_model_T_infty_of_isAcyclic`,
    `not_elementarilyEquivalent_ultraproduct_of_isAcyclic`
  - Definition & Proposition `\label{lift}` (`L956–1000`): `edgeLift_regular_and_egirth`,
    `edgeLift_regular_and_girth`
  - Proposition on vertex count (`L1004–1007`): `card_edgeLift_eq_mul_rpow`
  - Proposition `\label{nhedron}` (`L1011–1027`): `exists_family_regular_high_girth`
  - Theorem `\label{Tinfty-psf}` (`L1029–1033`): `isPseudofiniteTheory_T_reg`,
    `isPseudofiniteTheory_T_reg_inf`, `isPseudofiniteTheory_T_infty`,
    `isPseudofiniteTheory_T_reg_dist`, `isPseudofiniteTheory_T_reg_inf_dist`,
    `isPseudofiniteTheory_T_infty_dist`
  - Flexibility remark (`L1035–1036`): `isForestUltraproduct_of_monotone_unbounded`
  - Definition `\label{def-ultraprod-Tinfty}` & neighborhood remark (`L1042–1046`):
    `IsForestUltraproduct.infinite`, `IsForestUltraproduct.model_T_infty`,
    `IsForestUltraproduct.model_T_infty_dist`, `nonstdCardGraph_adj_eq_evalNonstdPoly`,
    `nonstdCardDist_one_eq_evalNonstdPoly`
  - Algebraic independence of $\alpha, \beta$ over $\mathbb{Z}$ (used across §§4.2, 5, 6):
    `eventually_eval_pos_of_leadingCoeffLex_pos`, `leadingCoeffLex_pos_of_eventually_nonneg`,
    `evalNonstdPoly_eq_zero_iff`, `evalNonstdPoly_injective`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter

/-! ## Ultraproduct Graph Carrier -/

/-- Canonical simple graph on the ultraproduct `(U : Filter I).Product V` of a family of simple
graphs `H : ∀ k, SimpleGraph (V k)`. -/
def ultraproductGraph {I : Type*} {V : I → Type*} (H : ∀ k, SimpleGraph (V k))
    (U : Ultrafilter I) : SimpleGraph ((U : Filter I).Product V) where
  Adj a b :=
    let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
    Structure.RelMap adj ![a, b]
  symm := ⟨fun a b hab ↦ by
    let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
    refine Quotient.inductionOn₂ a b
      (fun x y (hxy :
          Structure.RelMap adj
            ![(x : (U : Filter I).Product V), (y : (U : Filter I).Product V)]) ↦ ?_) hab
    have heq₁ : ![(x : (U : Filter I).Product V), (y : (U : Filter I).Product V)] =
        fun i : Fin 2 ↦ ((![x, y] i : ∀ k, V k) : (U : Filter I).Product V) := by
      ext i; fin_cases i <;> rfl
    rw [heq₁] at hxy
    erw [relMap_quotient_mk'] at hxy
    have hyx : ∀ᶠ k in (U : Filter I), (H k).Adj (y k) (x k) :=
      hxy.mono fun _ hk ↦ hk.symm
    have heq₂ : ![(y : (U : Filter I).Product V), (x : (U : Filter I).Product V)] =
        fun i : Fin 2 ↦ ((![y, x] i : ∀ k, V k) : (U : Filter I).Product V) := by
      ext i; fin_cases i <;> rfl
    change Structure.RelMap adj
      ![(y : (U : Filter I).Product V), (x : (U : Filter I).Product V)]
    rw [heq₂]
    erw [relMap_quotient_mk']
    exact hyx⟩
  loopless := ⟨fun a ha ↦ by
    let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
    refine Quotient.inductionOn a
      (fun x (hxx :
          Structure.RelMap adj
            ![(x : (U : Filter I).Product V), (x : (U : Filter I).Product V)]) ↦ ?_) ha
    have heq : ![(x : (U : Filter I).Product V), (x : (U : Filter I).Product V)] =
        fun i : Fin 2 ↦ ((![x, x] i : ∀ k, V k) : (U : Filter I).Product V) := by
      ext i; fin_cases i <;> rfl
    rw [heq] at hxx
    erw [relMap_quotient_mk'] at hxx
    obtain ⟨k, hk⟩ := hxx.exists
    exact (H k).loopless.irrefl (x k) hk⟩

/-- Adjacency in `ultraproductGraph H U` on representative sequences holds iff adjacency holds
eventually along `U`. -/
@[simp]
theorem ultraproductGraph_adj_cast {I : Type*} {V : I → Type*} (H : ∀ k, SimpleGraph (V k))
    (U : Ultrafilter I) (x y : ∀ k, V k) :
    (ultraproductGraph H U).Adj (x : (U : Filter I).Product V) (y : (U : Filter I).Product V) ↔
      ∀ᶠ k in (U : Filter I), (H k).Adj (x k) (y k) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  change Structure.RelMap adj
    ![(x : (U : Filter I).Product V), (y : (U : Filter I).Product V)] ↔ _
  have heq : ![(x : (U : Filter I).Product V), (y : (U : Filter I).Product V)] =
      fun i : Fin 2 ↦ ((![x, y] i : ∀ k, V k) : (U : Filter I).Product V) := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  erw [relMap_quotient_mk']
  rfl

/-- The `Language.graph.Structure` of `ultraproductGraph H U` is equal to the model-theoretic
ultraproduct structure `Ultraproduct.structure`. -/
theorem structure_ultraproductGraph {I : Type*} {V : I → Type*} (H : ∀ k, SimpleGraph (V k))
    (U : Ultrafilter I) :
    (ultraproductGraph H U).structure =
      @Ultraproduct.structure I V U Language.graph (fun k ↦ (H k).structure) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  ext n f xs
  · exact isEmptyElim f
  · match n, f with
    | 2, .adj =>
      have hxs : ![xs 0, xs 1] = xs := by
        ext i; fin_cases i <;> rfl
      change Structure.RelMap adj ![xs 0, xs 1] ↔ Structure.RelMap adj xs
      rw [hxs]

/-! ## Non-Ultraproducts of Finite Acyclic Graphs -/

/-- Every nonempty finite acyclic simple graph contains a vertex of degree at most `1`. -/
theorem exists_degree_le_one_of_finite_isAcyclic {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ∃ v : V, G.degree v ≤ 1 := by
  by_contra! h
  have hsum : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ h v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hacyc : G.edgeSet.ncard + 1 ≤ Nat.card V := hG.ncard_edgeSet_add_one_le_card
  have hedge : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hedge, Nat.card_eq_fintype_card] at hacyc
  omega

/-- No nonempty finite acyclic graph realizes `degAtLeastSentence 2`. -/
theorem not_realize_degAtLeastSentence_two_of_finite_isAcyclic {V : Type*} [Finite V]
    [Nonempty V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ¬ @Sentence.Realize _ V G.structure (degAtLeastSentence 2) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := exists_degree_le_one_of_finite_isAcyclic G hG
  rw [realize_degAtLeastSentence]
  rintro hall
  obtain ⟨y, hinj, hadj⟩ := hall v
  have hy0 : y 0 ∈ G.neighborFinset v := (G.mem_neighborFinset v (y 0)).mpr (hadj 0)
  have hy1 : y 1 ∈ G.neighborFinset v := (G.mem_neighborFinset v (y 1)).mpr (hadj 1)
  have hne : y 0 ≠ y 1 := fun heq ↦ absurd (hinj heq) (by decide)
  have hcard : 2 ≤ (G.neighborFinset v).card := Finset.one_lt_card.mpr ⟨y 0, hy0, y 1, hy1, hne⟩
  rw [G.card_neighborFinset_eq_degree] at hcard
  omega

/-- No ultraproduct of nonempty finite acyclic graphs realizes `degAtLeastSentence 2`. -/
theorem ultraproduct_not_realize_degAtLeastSentence_two_of_isAcyclic {I : Type*}
    {V : I → Type*} [∀ k, Finite (V k)] [∀ k, Nonempty (V k)]
    (G : ∀ k, SimpleGraph (V k)) (hG : ∀ k, (G k).IsAcyclic) (U : Ultrafilter I) :
    ¬ @Sentence.Realize _ ((U : Filter I).Product V)
      (@Ultraproduct.structure I V U Language.graph (fun k ↦ (G k).structure))
      (degAtLeastSentence 2) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (G k).structure
  rw [Ultraproduct.sentence_realize]
  intro hev
  obtain ⟨k, hk⟩ := hev.exists
  exact not_realize_degAtLeastSentence_two_of_finite_isAcyclic (G k) (hG k) hk

/-- No ultraproduct of nonempty finite acyclic graphs models `T_infty`. -/
theorem ultraproduct_not_model_T_infty_of_isAcyclic {I : Type*}
    {V : I → Type*} [∀ k, Finite (V k)] [∀ k, Nonempty (V k)]
    (G : ∀ k, SimpleGraph (V k)) (hG : ∀ k, (G k).IsAcyclic) (U : Ultrafilter I) :
    ¬ @Theory.Model _ ((U : Filter I).Product V)
      (@Ultraproduct.structure I V U Language.graph (fun k ↦ (G k).structure))
      T_infty := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (G k).structure
  intro hmod
  have hmem : degAtLeastSentence 2 ∈ T_infty := by
    rw [T_infty_def]
    exact Or.inl (Or.inr ⟨2, rfl⟩)
  exact ultraproduct_not_realize_degAtLeastSentence_two_of_isAcyclic G hG U
    (Theory.realize_sentence_of_mem T_infty hmem)

/-- No model of `T_infty` is elementarily equivalent to an ultraproduct of nonempty finite acyclic
graphs. -/
theorem not_elementarilyEquivalent_ultraproduct_of_isAcyclic {I : Type*}
    {V : I → Type*} [∀ k, Finite (V k)] [∀ k, Nonempty (V k)]
    (G : ∀ k, SimpleGraph (V k)) (hG : ∀ k, (G k).IsAcyclic) (U : Ultrafilter I)
    (M : Type*) [Language.graph.Structure M] [M ⊨ T_infty] :
    ¬ @ElementarilyEquivalent Language.graph M ((U : Filter I).Product V) _
      (@Ultraproduct.structure I V U Language.graph (fun k ↦ (G k).structure)) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (G k).structure
  intro heq
  have hmem : degAtLeastSentence 2 ∈ T_infty := by
    rw [T_infty_def]
    exact Or.inl (Or.inr ⟨2, rfl⟩)
  have hM2 : M ⊨ degAtLeastSentence 2 := Theory.realize_sentence_of_mem T_infty hmem
  have hU2 : (U : Filter I).Product V ⊨ degAtLeastSentence 2 :=
    (elementarilyEquivalent_iff.mp heq (degAtLeastSentence 2)).mp hM2
  exact ultraproduct_not_realize_degAtLeastSentence_two_of_isAcyclic G hG U hU2

/-! ## Edge Lift and High-Girth Regular Graph Families -/

private lemma natCast_girth_eq_egirth_of_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : ¬ G.IsAcyclic) : (G.girth : ℕ∞) = G.egirth := by
  obtain ⟨a, w, hw, hg⟩ := G.exists_girth_eq_length.mpr hG
  apply le_antisymm G.natCast_girth_le_egirth
  rw [hg]
  exact hw.egirth_le_length

/-- The edge lift of a `k`-regular graph is `k`-regular and doubles extended girth. -/
theorem edgeLift_regular_and_egirth {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [G.edgeLift.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.edgeLift.IsRegularOfDegree k ∧ G.edgeLift.egirth = 2 * G.egirth :=
  ⟨hreg.edgeLift, G.edgeLift_egirth⟩

/-- For any `k`-regular graph with a cycle (`¬ G.IsAcyclic`), its edge lift is non-acyclic,
`k`-regular, and has minimal cycle length `G.edgeLift.girth = 2 * G.girth`. -/
theorem edgeLift_regular_and_girth {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [G.edgeLift.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hG : ¬ G.IsAcyclic) :
    ¬ G.edgeLift.IsAcyclic ∧
      G.edgeLift.IsRegularOfDegree k ∧
      G.edgeLift.girth = 2 * G.girth := by
  have hL : ¬ G.edgeLift.IsAcyclic := mt G.edgeLift_isAcyclic_iff.mp hG
  refine ⟨hL, hreg.edgeLift, ?_⟩
  have hcast : ((G.edgeLift.girth : ℕ) : ℕ∞) = ((2 * G.girth : ℕ) : ℕ∞) := by
    rw [natCast_girth_eq_egirth_of_not_isAcyclic hL, G.edgeLift_egirth,
      Nat.cast_mul, Nat.cast_ofNat, natCast_girth_eq_egirth_of_not_isAcyclic hG]
  exact Nat.cast_injective hcast

/-- Exact natural and real exponential vertex count identities for the edge lift of a finite
`k`-regular graph: `|L[G]| = |G| * 2 ^ (|G| * k / 2) = |G| * (2 ^ (k / 2)) ^ |G|`. -/
theorem card_edgeLift_eq_mul_rpow {V : Type*} (G : SimpleGraph V) [Fintype V]
    [Fintype (V × (G.edgeSet → Bool))] [G.LocallyFinite] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    Fintype.card (V × (G.edgeSet → Bool)) = Fintype.card V * 2 ^ (Fintype.card V * k / 2) ∧
      (Fintype.card (V × (G.edgeSet → Bool)) : ℝ) =
        (Fintype.card V : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ Fintype.card V :=
  ⟨G.card_edgeLift_of_isRegularOfDegree hreg, G.card_edgeLift_real hreg⟩

/-- For arbitrary functions `d g : ℕ → ℕ`, there exists a family of nonempty finite `d(k)`-regular
graphs `H k` whose vertex counts diverge to infinity (`k + 1 ≤ |H_k|`) and whose extended girth
(as well as `ℕ`-valued girth whenever `H k` contains a cycle, which holds automatically for
`2 ≤ d k`) is at least `3 * g(k)`. -/
theorem exists_family_regular_high_girth (d g : ℕ → ℕ) :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (_ : ∀ k, DecidableRel (H k).Adj),
      Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop ∧
      (∀ k, k + 1 ≤ Fintype.card (V k)) ∧
      (∀ k, (H k).IsRegularOfDegree (d k)) ∧
      (∀ k, (3 * g k : ℕ∞) ≤ (H k).egirth) ∧
      (∀ k, ¬ (H k).IsAcyclic → 3 * g k ≤ (H k).girth) ∧
      (∀ k, 2 ≤ d k → ¬ (H k).IsAcyclic ∧ 3 * g k ≤ (H k).girth) := by
  obtain ⟨V, instFin, instNe, H, instDec, hprop⟩ := exists_family_regular_egirth_ge d g
  refine ⟨V, instFin, instNe, H, instDec, ?_, fun k ↦ (hprop k).1, fun k ↦ (hprop k).2.1,
    fun k ↦ (hprop k).2.2, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk1 := (hprop k).1
    omega
  · intro k hacyc
    have hg : ((3 * g k : ℕ) : ℕ∞) ≤ ((H k).girth : ℕ∞) := by
      rw [natCast_girth_eq_egirth_of_not_isAcyclic hacyc]
      simpa using (hprop k).2.2
    exact Nat.cast_le.mp hg
  · intro k hd2
    have hnot_acyc : ¬ (H k).IsAcyclic := by
      intro hacyc
      obtain ⟨v, hv⟩ := exists_degree_le_one_of_finite_isAcyclic (H k) hacyc
      have hdeg := (hprop k).2.1 v
      omega
    have hg : ((3 * g k : ℕ) : ℕ∞) ≤ ((H k).girth : ℕ∞) := by
      rw [natCast_girth_eq_egirth_of_not_isAcyclic hnot_acyc]
      simpa using (hprop k).2.2
    exact ⟨hnot_acyc, Nat.cast_le.mp hg⟩

/-! ## High-Girth Łoś Bridges, Acyclicity, and Distance Preservation -/

private def walkOfFinChain {W : Type*} (G : SimpleGraph W) :
    ∀ {k : ℕ} (z : Fin (k + 1) → W),
      (∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)) →
      G.Walk (z 0) (z (Fin.last k))
  | 0, _, _ => Walk.nil
  | k + 1, z, hadj =>
    Walk.cons (@Fin.castSucc_zero (k + 1) _ ▸ hadj 0)
      (walkOfFinChain G (fun i ↦ z i.succ) (fun i ↦ hadj i.succ))

private lemma length_walkOfFinChain {W : Type*} (G : SimpleGraph W) :
    ∀ {k : ℕ} (z : Fin (k + 1) → W) (hadj : ∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)),
      (walkOfFinChain G z hadj).length = k
  | 0, _, _ => rfl
  | _ + 1, z, hadj => by
    rw [walkOfFinChain, Walk.length_cons, length_walkOfFinChain]

private lemma support_walkOfFinChain {W : Type*} (G : SimpleGraph W) :
    ∀ {k : ℕ} (z : Fin (k + 1) → W) (hadj : ∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)),
      (walkOfFinChain G z hadj).support = (List.finRange (k + 1)).map z
  | 0, _, _ => rfl
  | k + 1, z, hadj => by
    rw [walkOfFinChain, Walk.support_cons, support_walkOfFinChain]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    rfl

private lemma edges_walkOfFinChain {W : Type*} (G : SimpleGraph W) :
    ∀ {k : ℕ} (z : Fin (k + 1) → W) (hadj : ∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)),
      (walkOfFinChain G z hadj).edges =
        (List.finRange k).map (fun i : Fin k ↦ s(z i.castSucc, z i.succ))
  | 0, _, _ => rfl
  | k + 1, z, hadj => by
    rw [walkOfFinChain, Walk.edges_cons, edges_walkOfFinChain]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [Fin.castSucc_zero]
    rfl

private lemma isPath_walkOfFinChain {W : Type*} {G : SimpleGraph W} {k : ℕ}
    {z : Fin (k + 1) → W} (hinj : Function.Injective z)
    (hadj : ∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)) :
    (walkOfFinChain G z hadj).IsPath := by
  rw [Walk.isPath_def, support_walkOfFinChain]
  exact (List.nodup_finRange (k + 1)).map hinj

private lemma realize_graphPathFormula_iff_exists_isPath {W : Type*} (G : SimpleGraph W)
    {α : Type*} (m : ℕ) (x y : α) (v : α → W) :
    @Formula.Realize _ W G.structure α (graphPathFormula m x y) v ↔
      ∃ p : G.Walk (v x) (v y), p.IsPath ∧ p.length = m := by
  rw [realize_graphPathFormula]
  constructor
  · rintro ⟨z, hz0, hzm, hinj, hadj⟩
    have hp : (walkOfFinChain G z hadj).IsPath := isPath_walkOfFinChain hinj hadj
    have hlen : (walkOfFinChain G z hadj).length = m := length_walkOfFinChain G z hadj
    exact ⟨(walkOfFinChain G z hadj).copy hz0 hzm,
      (Walk.isPath_copy _ hz0 hzm).mpr hp, (Walk.length_copy _ hz0 hzm).trans hlen⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i : Fin (p.length + 1) ↦ p.getVert i.1, p.getVert_zero,
      p.getVert_length, ?_, fun i ↦ p.adj_getVert_succ i.2⟩
    intro i j hij
    have hnodup : p.support.Nodup := hp.support_nodup
    have hi : (i : ℕ) < p.support.length := by rw [p.length_support]; exact i.2
    have hj : (j : ℕ) < p.support.length := by rw [p.length_support]; exact j.2
    have hi_le : (i : ℕ) ≤ p.length := Nat.le_of_lt_succ i.2
    have hj_le : (j : ℕ) ≤ p.length := Nat.le_of_lt_succ j.2
    have hget : p.support[i.1]'hi = p.support[j.1]'hj := by
      rwa [← p.getVert_eq_support_getElem hi_le, ← p.getVert_eq_support_getElem hj_le]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hget)

private lemma realize_graphPathFormula_iff_edist_eq_of_le_egirth {W : Type*}
    {G : SimpleGraph W} {m : ℕ} (hg : (2 * m : ℕ∞) ≤ G.egirth)
    {α : Type*} (x y : α) (v : α → W) :
    @Formula.Realize _ W G.structure α (graphPathFormula m x y) v ↔
      G.edist (v x) (v y) = m := by
  rw [realize_graphPathFormula_iff_exists_isPath]
  constructor
  · rintro ⟨p, hp, hlen⟩
    have hle : G.edist (v x) (v y) ≤ m := hlen ▸ G.edist_le p
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hne_top : G.edist (v x) (v y) ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨r, hr⟩ : ∃ r : ℕ, G.edist (v x) (v y) = r :=
        ⟨(G.edist (v x) (v y)).toNat, (ENat.natCast_toNat hne_top).symm⟩
      have hrm : r < m := by
        rw [hr] at hlt
        exact Nat.cast_lt.mp hlt
      obtain ⟨w₀, hw₀⟩ := G.exists_walk_of_edist_eq_coe hr
      classical
      let q := w₀.bypass
      have hq : q.IsPath := w₀.bypass_isPath
      have hq_len : q.length ≤ r := hw₀ ▸ w₀.length_bypass_le_length
      have hpq : p ≠ q := fun heq_pq ↦ by
        rw [heq_pq] at hlen
        omega
      obtain ⟨u', v', p', q', hp', hq', hcyc⟩ := hp.exists_isCycle_of_ne hq hpq
      have hcyc_len : (p'.append q'.reverse).length ≤ m + r := by
        rw [Walk.length_append, Walk.length_reverse]
        obtain ⟨ru₁, rv₁, hp_eq⟩ := hp'
        obtain ⟨ru₂, rv₂, hq_eq⟩ := hq'
        have hp'_le : p'.length ≤ m := by
          rw [hp_eq, Walk.length_append, Walk.length_append] at hlen
          omega
        have hq'_le : q'.length ≤ r := by
          have hq_eq_len : q.length = ru₂.length + q'.length + rv₂.length := by
            rw [hq_eq, Walk.length_append, Walk.length_append]
          omega
        omega
      have heg : G.egirth ≤ (p'.append q'.reverse).length := hcyc.egirth_le_length
      have hlt_eg : ((p'.append q'.reverse).length : ℕ∞) < (2 * m : ℕ∞) := by
        exact_mod_cast (by omega : (p'.append q'.reverse).length < 2 * m)
      exact not_lt_of_ge (hg.trans heg) hlt_eg
    · exact heq
  · intro hed
    obtain ⟨w₀, hw₀⟩ := G.exists_walk_of_edist_eq_coe hed
    classical
    refine ⟨w₀.bypass, w₀.bypass_isPath, le_antisymm (hw₀ ▸ w₀.length_bypass_le_length) ?_⟩
    have hle : (m : ℕ∞) ≤ (w₀.bypass.length : ℕ∞) := hed ▸ G.edist_le w₀.bypass
    exact Nat.cast_le.mp hle

/-- If `(n + 1 : ℕ∞) ≤ G.egirth`, then `G` realizes `noCycleSentence n`. -/
theorem realize_noCycleSentence_of_le_egirth {W : Type*} (G : SimpleGraph W) {n : ℕ}
    (hg : (n + 1 : ℕ∞) ≤ G.egirth) :
    @Sentence.Realize _ W G.structure (noCycleSentence n) := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · exact realize_noCycleSentence_of_lt_three G hn3
  · rw [realize_noCycleSentence_of_three_le G hn3]
    intro y hinj hadj hadj_last
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    let z : Fin ((k + 2) + 1) → W := y
    have hadj' : ∀ i : Fin (k + 2), G.Adj (z i.castSucc) (z i.succ) := fun i ↦ hadj i
    let p₀ := walkOfFinChain G z hadj'
    have hp₀ : p₀.IsPath := isPath_walkOfFinChain hinj hadj'
    have hnot_mem : s(z 0, z (Fin.last (k + 2))) ∉ p₀.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse, edges_walkOfFinChain, List.mem_map]
      rintro ⟨i, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi0 : i.castSucc = (0 : Fin (k + 3)) := hinj h1
        have hilast : i.succ = Fin.last (k + 2) := hinj h2
        have hval0 : i.1 = 0 := congrArg Fin.val hi0
        have hvallast : i.1 + 1 = k + 2 := congrArg Fin.val hilast
        omega
      · have hi0 : i.succ = (0 : Fin (k + 3)) := hinj h2
        have hval0 : i.1 + 1 = 0 := congrArg Fin.val hi0
        omega
    let c : G.Walk (z 0) (z 0) := Walk.cons hadj_last.symm p₀.reverse
    have hc : c.IsCycle :=
      (Walk.cons_isCycle_iff p₀.reverse hadj_last.symm).mpr ⟨hp₀.reverse, hnot_mem⟩
    have hlen : c.length = k + 3 := by
      change (Walk.cons hadj_last.symm p₀.reverse).length = k + 3
      rw [Walk.length_cons, Walk.length_reverse, length_walkOfFinChain]
    have heg : G.egirth ≤ (k + 3 : ℕ∞) := by
      simpa [hlen] using hc.egirth_le_length
    have hlt : ((k + 3 : ℕ) : ℕ∞) < ((k + 3 + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self (k + 3)
    exact not_lt_of_ge (hg.trans heg) hlt

/-- A simple graph `G` is acyclic if and only if `G.structure` realizes `noCycleSentence n` for
every `n : ℕ`. -/
theorem isAcyclic_iff_forall_realize_noCycleSentence {W : Type*} (G : SimpleGraph W) :
    G.IsAcyclic ↔ ∀ n : ℕ, @Sentence.Realize _ W G.structure (noCycleSentence n) := by
  constructor
  · intro hG n
    refine realize_noCycleSentence_of_le_egirth G ?_
    rw [hG.egirth_eq_top]
    exact le_top
  · intro hall v c hc
    have hn3 : 3 ≤ c.length := hc.three_le_length
    have hreal := (realize_noCycleSentence_of_three_le G hn3).mp (hall c.length)
    let y : Fin c.length → W := fun i ↦ c.getVert i.1
    have hinj : Function.Injective y := by
      intro i j hij
      have hnodup : c.support.dropLast.Nodup := hc.nodup_dropLast_support
      have hlen_dl : c.support.dropLast.length = c.length := by
        rw [List.length_dropLast, c.length_support]
        omega
      have hi_dl : (i : ℕ) < c.support.dropLast.length := by rw [hlen_dl]; exact i.2
      have hj_dl : (j : ℕ) < c.support.dropLast.length := by rw [hlen_dl]; exact j.2
      have hi_le : (i : ℕ) ≤ c.length := Nat.le_of_lt i.2
      have hj_le : (j : ℕ) ≤ c.length := Nat.le_of_lt j.2
      have hget : c.support.dropLast[i.1]'hi_dl = c.support.dropLast[j.1]'hj_dl := by
        rw [List.getElem_dropLast, List.getElem_dropLast,
          ← c.getVert_eq_support_getElem hi_le, ← c.getVert_eq_support_getElem hj_le]
        exact hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hget)
    have hadj : ∀ i : Fin (c.length - 1),
        G.Adj (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) :=
      fun i ↦ c.adj_getVert_succ (by omega)
    have hadj_last : G.Adj (y ⟨c.length - 1, by omega⟩) (y ⟨0, by omega⟩) := by
      have hstep : G.Adj (c.getVert (c.length - 1)) (c.getVert (c.length - 1 + 1)) :=
        c.adj_getVert_succ (by omega)
      have hlen_eq : c.length - 1 + 1 = c.length := by omega
      rw [hlen_eq, c.getVert_length] at hstep
      have h0 : y ⟨0, by omega⟩ = v := c.getVert_zero
      rw [h0]
      exact hstep
    exact hreal y hinj hadj hadj_last

/-- If `(H k).egirth` diverges to `∞` along `U`, then `ultraproductGraph H U` realizes every
`noCycleSentence n` and is acyclic. -/
theorem isAcyclic_ultraproductGraph_of_eventually_egirth {I : Type*} {V : I → Type*}
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) (U : Ultrafilter I)
    (hg : ∀ N : ℕ, ∀ᶠ k in (U : Filter I), (N : ℕ∞) ≤ (H k).egirth) :
    (∀ n : ℕ, @Sentence.Realize _ ((U : Filter I).Product V)
      (@Ultraproduct.structure I V U Language.graph (fun k ↦ (H k).structure))
      (noCycleSentence n)) ∧
    (ultraproductGraph H U).IsAcyclic := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  have hall : ∀ n : ℕ, (U : Filter I).Product V ⊨ noCycleSentence n := fun n ↦ by
    rw [Ultraproduct.sentence_realize]
    exact (hg (n + 1)).mono fun k hk ↦ realize_noCycleSentence_of_le_egirth (H k) hk
  refine ⟨hall, (isAcyclic_iff_forall_realize_noCycleSentence (ultraproductGraph H U)).mpr ?_⟩
  intro n
  rw [structure_ultraproductGraph]
  exact hall n

/-- If `(H k).egirth` diverges to `∞` along `U`, then finite graph distances in
`ultraproductGraph H U` are computed coordinatewise along `U`. -/
theorem edist_ultraproductGraph_cast_eq_coe_iff {I : Type*} {V : I → Type*}
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) (U : Ultrafilter I)
    (hg : ∀ N : ℕ, ∀ᶠ k in (U : Filter I), (N : ℕ∞) ≤ (H k).egirth)
    (m : ℕ) (x y : ∀ k, V k) :
    (ultraproductGraph H U).edist
        (x : (U : Filter I).Product V) (y : (U : Filter I).Product V) = m ↔
      ∀ᶠ k in (U : Filter I), (H k).edist (x k) (y k) = m := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  have hacyc : (ultraproductGraph H U).IsAcyclic :=
    (isAcyclic_ultraproductGraph_of_eventually_egirth H U hg).2
  have heg_top : (2 * m : ℕ∞) ≤ (ultraproductGraph H U).egirth := by
    rw [hacyc.egirth_eq_top]
    exact le_top
  let xy : Fin 2 → (U : Filter I).Product V :=
    fun i ↦ ((![x, y] i : ∀ k, V k) : (U : Filter I).Product V)
  have h1 : (ultraproductGraph H U).edist
        (x : (U : Filter I).Product V) (y : (U : Filter I).Product V) = m ↔
      @Formula.Realize _ _ (ultraproductGraph H U).structure (Fin 2)
        (graphPathFormula m 0 1) xy :=
    (realize_graphPathFormula_iff_edist_eq_of_le_egirth heg_top (0 : Fin 2) 1 xy).symm
  rw [h1, structure_ultraproductGraph]
  exact (Ultraproduct.realize_formula_cast (graphPathFormula m (0 : Fin 2) 1) ![x, y]).trans
    (Filter.eventually_congr ((hg (2 * m)).mono fun k hk ↦ by
      simpa using
        realize_graphPathFormula_iff_edist_eq_of_le_egirth hk (0 : Fin 2) 1 ![x k, y k]))

/-- If `(H k).egirth` diverges to `∞` along `U`, then `distStructure (ultraproductGraph H U)`
coincides with the ultraproduct of the `distLang`-structures `distStructure (H k)`. -/
theorem distStructure_ultraproductGraph_eq {I : Type*} {V : I → Type*}
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) (U : Ultrafilter I)
    (hg : ∀ N : ℕ, ∀ᶠ k in (U : Filter I), (N : ℕ∞) ≤ (H k).egirth) :
    distStructure (ultraproductGraph H U) =
      @Ultraproduct.structure I V U distLang (fun k ↦ distStructure (H k)) := by
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  ext n f xs
  · exact Empty.elim f
  · cases f with
    | dist m =>
      change @Structure.RelMap distLang _ (distStructure (ultraproductGraph H U)) 2
          (DistRel.dist m) xs ↔
        Structure.RelMap (distRelSym m) xs
      rw [relMap_distStructure]
      let x₀ : ∀ k, V k := @Quotient.out _ ((U : Filter I).productSetoid V) (xs 0)
      let x₁ : ∀ k, V k := @Quotient.out _ ((U : Filter I).productSetoid V) (xs 1)
      have hx0 : (x₀ : (U : Filter I).Product V) = xs 0 :=
        @Quotient.out_eq _ ((U : Filter I).productSetoid V) (xs 0)
      have hx1 : (x₁ : (U : Filter I).Product V) = xs 1 :=
        @Quotient.out_eq _ ((U : Filter I).productSetoid V) (xs 1)
      have hxs : xs = fun i : Fin 2 ↦ ((![x₀, x₁] i : ∀ k, V k) : (U : Filter I).Product V) := by
        ext i; fin_cases i
        · exact hx0.symm
        · exact hx1.symm
      rw [← hx0, ← hx1, edist_ultraproductGraph_cast_eq_coe_iff H U hg m x₀ x₁, hxs]
      erw [relMap_quotient_mk']
      refine Filter.eventually_congr (Eventually.of_forall fun k ↦ ?_)
      exact (relMap_distStructure (H k) m (fun i ↦ (![x₀, x₁] i) k)).symm

/-! ## Pseudofiniteness of $\mathcal{T}_r$ and $\mathcal{T}_\infty$ -/

private lemma realize_cardAtLeastSentence_of_le_card (L : Language) {W : Type*} [Fintype W]
    [L.Structure W] {N : ℕ} (hN : N ≤ Fintype.card W) :
    W ⊨ cardAtLeastSentence L N := by
  rw [realize_cardAtLeastSentence]
  let e := Fintype.equivFin W
  exact ⟨fun i ↦ e.symm (Fin.castLE hN i), e.symm.injective.comp (Fin.castLE_injective hN)⟩

private lemma infinite_of_forall_realize_cardAtLeastSentence {L : Language} {M : Type*}
    [L.Structure M] (h : ∀ N : ℕ, M ⊨ cardAtLeastSentence L N) :
    Infinite M := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let _ : Fintype M := Fintype.ofFinite M
  obtain ⟨f, hf⟩ := (realize_cardAtLeastSentence (Fintype.card M + 1)).mp (h (Fintype.card M + 1))
  have hle : Fintype.card M + 1 ≤ Fintype.card M := by
    simpa using Fintype.card_le_of_injective f hf
  omega

/-- If `Fintype.card (V k)` is eventually arbitrarily large along `U`, then the ultraproduct
`(U : Filter I).Product V` is infinite. -/
theorem infinite_ultraproduct_of_eventually_card_ge {I : Type*} {V : I → Type*}
    [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)] (U : Ultrafilter I)
    (hcard : ∀ N : ℕ, ∀ᶠ k in (U : Filter I), N ≤ Fintype.card (V k)) :
    Infinite ((U : Filter I).Product V) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (⊥ : SimpleGraph (V k)).structure
  refine infinite_of_forall_realize_cardAtLeastSentence (L := Language.graph) fun N ↦ ?_
  rw [Ultraproduct.sentence_realize]
  exact (hcard N).mono fun k hk ↦ realize_cardAtLeastSentence_of_le_card Language.graph hk

private lemma realize_degExactSentence_of_isRegularOfDegree {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    @Sentence.Realize _ W G.structure (degExactSentence r) := by
  rw [realize_degExactSentence]
  intro x
  have hcard : Fintype.card (G.neighborSet x) = r := by
    rw [G.card_neighborSet_eq_degree, hreg x]
  let e : G.neighborSet x ≃ Fin r := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective,
    fun i ↦ (e.symm i).2, fun z hz ↦ ⟨e ⟨z, hz⟩, by simp⟩⟩

private lemma realize_degAtLeastSentence_of_isRegularOfDegree_ge {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {d n : ℕ} (hreg : G.IsRegularOfDegree d)
    (hn : n ≤ d) :
    @Sentence.Realize _ W G.structure (degAtLeastSentence n) := by
  rw [realize_degAtLeastSentence]
  intro x
  have hcard : Fintype.card (G.neighborSet x) = d := by
    rw [G.card_neighborSet_eq_degree, hreg x]
  let e : G.neighborSet x ≃ Fin d := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i ↦ (e.symm (Fin.castLE hn i)).1,
    Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hn)),
    fun i ↦ (e.symm (Fin.castLE hn i)).2⟩

private lemma isExpansionOn_graphToDistLHom {W : Type*} (G : SimpleGraph W) :
    @LHom.IsExpansionOn _ _ graphToDistLHom W G.structure (distStructure G) := by
  let _ : Language.graph.Structure W := G.structure
  let _ : distLang.Structure W := distStructure G
  refine ⟨fun {n} f _ ↦ Empty.elim f, fun {n} R x ↦ ?_⟩
  match n, R with
  | 2, .adj =>
    simp only [eq_iff_iff]
    change @Structure.RelMap distLang W (distStructure G) 2 (DistRel.dist 1) x ↔ G.Adj (x 0) (x 1)
    rw [relMap_distStructure]
    exact G.edist_eq_one_iff_adj

private lemma realize_distDefSentence_of_isAcyclic {W : Type*} {G : SimpleGraph W}
    (hG : G.IsAcyclic) (k : ℕ) :
    @Sentence.Realize distLang W (distStructure G) (distDefSentence k) := by
  let _ : Language.graph.Structure W := G.structure
  let _ : distLang.Structure W := distStructure G
  let _ : graphToDistLHom.IsExpansionOn W := isExpansionOn_graphToDistLHom G
  rw [distDefSentence_def]
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_relabel, realize_distAtomFormula, Term.realize_var, Sum.elim_inr,
    LHom.realize_onFormula]
  intro x
  have heg : (2 * k : ℕ∞) ≤ G.egirth := by
    rw [hG.egirth_eq_top]
    exact le_top
  exact (realize_graphPathFormula_iff_edist_eq_of_le_egirth heg (0 : Fin 2) 1 x).symm

private lemma model_distTheory_of_isAcyclic {W : Type*} {G : SimpleGraph W}
    (hG : G.IsAcyclic) {T : Language.graph.Theory}
    (hT : @Theory.Model _ W G.structure T) :
    @Theory.Model distLang W (distStructure G)
      (graphToDistLHom.onTheory T ∪ Set.range distDefSentence) := by
  let _ : Language.graph.Structure W := G.structure
  let _ : distLang.Structure W := distStructure G
  let _ : graphToDistLHom.IsExpansionOn W := isExpansionOn_graphToDistLHom G
  rw [Theory.model_union_iff]
  refine ⟨(graphToDistLHom.onTheory_model T).mpr hT, ?_⟩
  rw [Theory.model_iff]
  rintro φ ⟨k, rfl⟩
  exact realize_distDefSentence_of_isAcyclic hG k

private lemma exists_ultraproduct_model_T_reg_inf (r : ℕ) :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (U : Ultrafilter ℕ),
      (U : Filter ℕ) ≤ cofinite ∧
      Infinite ((U : Filter ℕ).Product V) ∧
      (∀ N : ℕ, ∀ᶠ k in (U : Filter ℕ), (N : ℕ∞) ≤ (H k).egirth) ∧
      @Theory.Model _ ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (T_reg_inf r) := by
  obtain ⟨V, instFin, instNe, H, instDec, _, hcard, hreg, hg, _, _⟩ :=
    exists_family_regular_high_girth (fun _ ↦ r) (fun k ↦ k)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU_cof : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  have hU_top : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hev_card : ∀ N : ℕ, ∀ᶠ k in (U : Filter ℕ), N ≤ Fintype.card (V k) := fun N ↦
    hU_top (eventually_atTop.mpr ⟨N, fun k hk ↦ by have := hcard k; omega⟩)
  have hev_girth : ∀ N : ℕ, ∀ᶠ k in (U : Filter ℕ), (N : ℕ∞) ≤ (H k).egirth := fun N ↦
    hU_top (eventually_atTop.mpr ⟨N, fun k hk ↦ by
      refine le_trans ?_ (hg k)
      exact_mod_cast (by omega : N ≤ 3 * k)⟩)
  refine ⟨V, instFin, instNe, H, U, hU_cof,
    infinite_ultraproduct_of_eventually_card_ge U hev_card, hev_girth, ?_⟩
  rw [structure_ultraproductGraph]
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  rw [T_reg_inf_def, T_reg_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_union_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← structure_ultraproductGraph]
    exact simpleGraph_model (ultraproductGraph H U)
  · rw [Theory.model_singleton_iff, Ultraproduct.sentence_realize]
    exact Eventually.of_forall fun k ↦ realize_degExactSentence_of_isRegularOfDegree (H k) (hreg k)
  · rw [Theory.model_iff]
    rintro φ ⟨n, rfl⟩
    exact (isAcyclic_ultraproductGraph_of_eventually_egirth H U hev_girth).1 n
  · rw [Theory.model_iff]
    rintro φ ⟨N, rfl⟩
    rw [Ultraproduct.sentence_realize]
    exact (hev_card N).mono fun k hk ↦ realize_cardAtLeastSentence_of_le_card Language.graph hk

/-- The infinite-model $r$-regular acyclic graph theory `T_reg_inf r` is pseudofinite. -/
theorem isPseudofiniteTheory_T_reg_inf (r : ℕ) :
    IsPseudofiniteTheory Language.graph (T_reg_inf r) := by
  rw [isPseudofiniteTheory_iff]
  obtain ⟨V, instFin, instNe, H, U, hU, hinf, _, hmod⟩ := exists_ultraproduct_model_T_reg_inf r
  refine ⟨V, instFin, instNe, fun k ↦ (H k).structure, U, hU, hinf, ?_⟩
  rwa [← structure_ultraproductGraph]

/-- The $r$-regular acyclic graph theory `T_reg r` is pseudofinite. -/
theorem isPseudofiniteTheory_T_reg (r : ℕ) :
    IsPseudofiniteTheory Language.graph (T_reg r) := by
  rw [isPseudofiniteTheory_iff]
  obtain ⟨V, instFin, instNe, instStr, U, hU, hinf, hmod⟩ :=
    isPseudofiniteTheory_iff.mp (isPseudofiniteTheory_T_reg_inf r)
  refine ⟨V, instFin, instNe, instStr, U, hU, hinf, hmod.mono ?_⟩
  rw [T_reg_inf_def]
  exact Set.subset_union_left

/-- The infinite-model $r$-regular acyclic theory `T_reg_inf_dist r` in `distLang` is
pseudofinite. -/
theorem isPseudofiniteTheory_T_reg_inf_dist (r : ℕ) :
    IsPseudofiniteTheory distLang (T_reg_inf_dist r) := by
  rw [isPseudofiniteTheory_iff]
  obtain ⟨V, instFin, instNe, H, U, hU, hinf, hev_girth, hmod⟩ :=
    exists_ultraproduct_model_T_reg_inf r
  refine ⟨V, instFin, instNe, fun k ↦ distStructure (H k), U, hU, hinf, ?_⟩
  rw [← distStructure_ultraproductGraph_eq H U hev_girth, T_reg_inf_dist_def]
  exact model_distTheory_of_isAcyclic
    (isAcyclic_ultraproductGraph_of_eventually_egirth H U hev_girth).2 hmod

/-- The $r$-regular acyclic theory `T_reg_dist r` in `distLang` is pseudofinite. -/
theorem isPseudofiniteTheory_T_reg_dist (r : ℕ) :
    IsPseudofiniteTheory distLang (T_reg_dist r) := by
  rw [isPseudofiniteTheory_iff]
  obtain ⟨V, instFin, instNe, instStr, U, hU, hinf, hmod⟩ :=
    isPseudofiniteTheory_iff.mp (isPseudofiniteTheory_T_reg_inf_dist r)
  refine ⟨V, instFin, instNe, instStr, U, hU, hinf, hmod.mono ?_⟩
  rw [T_reg_dist_def, T_reg_inf_dist_def, T_reg_inf_def]
  refine Set.union_subset_union_left _ ?_
  exact Set.image_mono Set.subset_union_left

/-! ## Forest Ultraproducts (`IsForestUltraproduct`) and Nonstandard Neighborhood Sizes -/

/-- Any family of nonempty finite `d(k)`-regular graphs `H k` of extended girth at least `g(k)`
with monotone unbounded `d, g : ℕ → ℕ` and non-principal ultrafilter `U` forms a forest
ultraproduct (`IsForestUltraproduct H d U`). -/
theorem isForestUltraproduct_of_monotone_unbounded {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (H k).Adj]
    {d g : ℕ → ℕ} (hd_mono : Monotone d) (hg_mono : Monotone g)
    (hd_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ d k) (hg_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ g k)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hgirth : ∀ k, (g k : ℕ∞) ≤ (H k).egirth) :
    IsForestUltraproduct H d U := by
  have hU_top : (U : Filter ℕ) ≤ atTop := by rwa [← Nat.cofinite_eq_atTop]
  rw [isForestUltraproduct_iff]
  refine ⟨inferInstance, hreg, hU, fun N ↦ ?_, fun N ↦ ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hd_unb N
    exact hU_top (eventually_atTop.mpr ⟨k₀, fun k hk ↦ hk₀.trans (hd_mono hk)⟩)
  · obtain ⟨k₁, hk₁⟩ := hg_unb N
    refine hU_top (eventually_atTop.mpr ⟨k₁, fun k hk ↦ ?_⟩)
    exact (Nat.cast_le.mpr (hk₁.trans (hg_mono hk))).trans (hgirth k)

/-- Along any forest ultraproduct, finite vertex counts `Fintype.card (V k)` diverge to `∞`. -/
theorem IsForestUltraproduct.eventually_card_ge {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) (N : ℕ) :
    ∀ᶠ k in (U : Filter ℕ), N ≤ Fintype.card (V k) := by
  obtain ⟨hne, hreg, _, hd, hg⟩ := isForestUltraproduct_iff.mp hF
  refine ((hd (N + 1)).and (hg (2 * 1 + 1))).mono fun k ⟨hk_d, hk_g⟩ ↦ ?_
  let _ : Nonempty (V k) := hne k
  have hmoore := pow_sub_one_le_card_of_isRegularOfDegree_egirth (hreg k) hk_g
  simp only [pow_one] at hmoore
  omega

/-- Every forest ultraproduct has an infinite underlying carrier `(U : Filter ℕ).Product V`. -/
theorem IsForestUltraproduct.infinite {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    Infinite ((U : Filter ℕ).Product V) := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  exact infinite_ultraproduct_of_eventually_card_ge U hF.eventually_card_ge

/-- Every forest ultraproduct graph `ultraproductGraph H U` is acyclic. -/
theorem IsForestUltraproduct.isAcyclic {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    (ultraproductGraph H U).IsAcyclic := by
  obtain ⟨hne, _, _, _, hg⟩ := isForestUltraproduct_iff.mp hF
  exact (isAcyclic_ultraproductGraph_of_eventually_egirth H U hg).2

/-- Every forest ultraproduct models the everywhere infinite forest theory `T_infty` in
`Language.graph`. -/
theorem IsForestUltraproduct.model_T_infty {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    @Theory.Model _ ((U : Filter ℕ).Product V) (ultraproductGraph H U).structure T_infty := by
  obtain ⟨hne, hreg, _, hd, hg⟩ := isForestUltraproduct_iff.mp hF
  rw [structure_ultraproductGraph]
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  rw [T_infty_def, Theory.model_union_iff, Theory.model_union_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← structure_ultraproductGraph]
    exact simpleGraph_model (ultraproductGraph H U)
  · rw [Theory.model_iff]
    rintro φ ⟨n, rfl⟩
    rw [Ultraproduct.sentence_realize]
    exact (hd n).mono fun k hk ↦
      realize_degAtLeastSentence_of_isRegularOfDegree_ge (H k) (hreg k) hk
  · rw [Theory.model_iff]
    rintro φ ⟨n, rfl⟩
    exact (isAcyclic_ultraproductGraph_of_eventually_egirth H U hg).1 n

/-- In any forest ultraproduct, `distStructure (ultraproductGraph H U)` coincides with the
ultraproduct of `distStructure (H k)` and models `T_infty_dist`. -/
theorem IsForestUltraproduct.model_T_infty_dist {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    distStructure (ultraproductGraph H U) =
        @Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k)) ∧
      @Theory.Model distLang ((U : Filter ℕ).Product V)
        (distStructure (ultraproductGraph H U)) T_infty_dist := by
  obtain ⟨hne, _, _, _, hg⟩ := isForestUltraproduct_iff.mp hF
  refine ⟨distStructure_ultraproductGraph_eq H U hg, ?_⟩
  rw [T_infty_dist_def]
  exact model_distTheory_of_isAcyclic hF.isAcyclic hF.model_T_infty

private lemma exists_forestUltraproduct :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (H : ∀ k, SimpleGraph (V k))
      (_ : ∀ k, DecidableRel (H k).Adj),
      IsForestUltraproduct H (fun k ↦ k) (hyperfilter ℕ) := by
  obtain ⟨V, instFin, instNe, H, instDec, _, _, hreg, hg, _, _⟩ :=
    exists_family_regular_high_girth (fun k ↦ k) (fun k ↦ k)
  exact ⟨V, instFin, H, instDec,
    isForestUltraproduct_of_monotone_unbounded H monotone_id monotone_id
      (fun N ↦ ⟨N, le_rfl⟩) (fun N ↦ ⟨N, le_rfl⟩) hyperfilter_le_cofinite hreg
      (fun k ↦ le_trans (by exact_mod_cast (by omega : k ≤ 3 * k)) (hg k))⟩

/-- The theory `T_infty` of the everywhere infinite forest in `Language.graph` is pseudofinite. -/
theorem isPseudofiniteTheory_T_infty :
    IsPseudofiniteTheory Language.graph T_infty := by
  rw [isPseudofiniteTheory_iff]
  obtain ⟨V, instFin, H, instDec, hF⟩ := exists_forestUltraproduct
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  refine ⟨V, instFin, inferInstance, fun k ↦ (H k).structure,
    hyperfilter ℕ, hyperfilter_le_cofinite, hF.infinite, ?_⟩
  rw [← structure_ultraproductGraph]
  exact hF.model_T_infty

/-- The theory `T_infty_dist` of the everywhere infinite forest in `distLang` is pseudofinite. -/
theorem isPseudofiniteTheory_T_infty_dist :
    IsPseudofiniteTheory distLang T_infty_dist := by
  rw [isPseudofiniteTheory_iff]
  obtain ⟨V, instFin, H, instDec, hF⟩ := exists_forestUltraproduct
  refine ⟨V, instFin, (isForestUltraproduct_iff.mp hF).1, fun k ↦ distStructure (H k),
    hyperfilter ℕ, hyperfilter_le_cofinite, hF.infinite, ?_⟩
  rw [← hF.model_T_infty_dist.1]
  exact hF.model_T_infty_dist.2

/-- Pointwise fiber cardinality of the adjacency formula `x R a` in a finite simple graph equals
`G.degree a`. -/
theorem fiberCard_adj_eq_degree {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (a : W) :
    @fiberCard Language.graph W G.structure 1 1
      (Relations.formula₂ adj (Term.var (.inl (0 : Fin 1))) (Term.var (.inr (0 : Fin 1)))) ![a] =
      G.degree a := by
  let _ : Language.graph.Structure W := G.structure
  rw [fiberCard_def, ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨y.1 0, ?_⟩
      invFun := fun z ↦ ⟨fun _ ↦ z.1, ?_⟩
      left_inv := fun y ↦ by ext i; fin_cases i; rfl
      right_inv := fun z ↦ by ext; rfl }
  · have hy := y.2
    simp only [Set.mem_ofPred_eq, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero] at hy
    exact (G.mem_neighborSet a (y.1 0)).mpr hy.symm
  · simp only [Set.mem_ofPred_eq, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero]
    exact z.2.symm

/-- Pointwise fiber cardinality of the `D_1(x, a)` formula in `distStructure G` equals
`G.degree a`. -/
theorem fiberCard_distAtomFormula_one_eq_degree {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (a : W) :
    @fiberCard distLang W (distStructure G) 1 1
      (distAtomFormula 1 (Term.var (.inl (0 : Fin 1))) (Term.var (.inr (0 : Fin 1)))) ![a] =
      G.degree a := by
  let _ : distLang.Structure W := distStructure G
  rw [fiberCard_def, ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨y.1 0, ?_⟩
      invFun := fun z ↦ ⟨fun _ ↦ z.1, ?_⟩
      left_inv := fun y ↦ by ext i; fin_cases i; rfl
      right_inv := fun z ↦ by ext; rfl }
  · have hy := y.2
    simp only [Set.mem_ofPred_eq, realize_distAtomFormula, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero] at hy
    exact (G.mem_neighborSet a (y.1 0)).mpr (G.edist_eq_one_iff_adj.mp hy).symm
  · simp only [Set.mem_ofPred_eq, realize_distAtomFormula, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero]
    exact G.edist_eq_one_iff_adj.mpr z.2.symm

private lemma exists_cast_rep_tuple {V : ℕ → Type*} (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ a_rep : Fin m → ∀ k, V k, a = fun r ↦ (a_rep r : (U : Filter ℕ).Product V) :=
  ⟨fun r ↦ @Quotient.out _ ((U : Filter ℕ).productSetoid V) (a r),
    funext fun r ↦ (@Quotient.out_eq _ ((U : Filter ℕ).productSetoid V) (a r)).symm⟩

private lemma exists_cast_rep_singleton {V : ℕ → Type*} (U : Ultrafilter ℕ)
    (a : (U : Filter ℕ).Product V) :
    ∃ a₀ : ∀ k, V k,
      (![a] : Fin 1 → (U : Filter ℕ).Product V) = fun _ ↦ (a₀ : (U : Filter ℕ).Product V) := by
  refine ⟨@Quotient.out _ ((U : Filter ℕ).productSetoid V) a, ?_⟩
  ext r; fin_cases r
  exact (@Quotient.out_eq _ ((U : Filter ℕ).productSetoid V) a).symm

/-- The nonstandard universe cardinality of `⊤` in `Language.graph` equals `[|V k|]_U`. -/
theorem nonstdCardGraph_top_eq_germ {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (H : ∀ k, SimpleGraph (V k)) (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    nonstdCardGraph H U (⊤ : Language.graph.Formula (Fin 1 ⊕ Fin m)) a =
      toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (Fintype.card (V k) : ℤ)) := by
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple U a
  rw [nonstdCardGraph_cast, toFilterGerm_eq_iff]
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  exact Eventually.of_forall fun k ↦ by simp [fiberCard_top, Nat.card_eq_fintype_card]

/-- The nonstandard universe cardinality of `⊤` in `Language.graph` equals
`evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 0)`. -/
theorem nonstdCardGraph_top_eq_evalNonstdPoly {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (H : ∀ k, SimpleGraph (V k)) (d : ℕ → ℕ) (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    nonstdCardGraph H U (⊤ : Language.graph.Formula (Fin 1 ⊕ Fin m)) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 0) := by
  rw [nonstdCardGraph_top_eq_germ, evalNonstdPoly_eq_germ]
  simp

/-- The nonstandard universe cardinality of `⊤` in `distLang` equals `[|V k|]_U`. -/
theorem nonstdCardDist_top_eq_germ {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (H : ∀ k, SimpleGraph (V k)) (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    nonstdCardDist H U (⊤ : distLang.Formula (Fin 1 ⊕ Fin m)) a =
      toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (Fintype.card (V k) : ℤ)) := by
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple U a
  rw [nonstdCardDist_cast, toFilterGerm_eq_iff]
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  exact Eventually.of_forall fun k ↦ by simp [fiberCard_top, Nat.card_eq_fintype_card]

/-- The nonstandard universe cardinality of `⊤` in `distLang` equals
`evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 0)`. -/
theorem nonstdCardDist_top_eq_evalNonstdPoly {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (H : ∀ k, SimpleGraph (V k)) (d : ℕ → ℕ) (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    nonstdCardDist H U (⊤ : distLang.Formula (Fin 1 ⊕ Fin m)) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 0) := by
  rw [nonstdCardDist_top_eq_germ, evalNonstdPoly_eq_germ]
  simp

/-- In any ultraproduct of `d(k)`-regular finite graphs (and in particular any forest
ultraproduct), the neighborhood `x R a` of every vertex `a` has nonstandard cardinality
`[d(k)]_U`. -/
theorem nonstdCardGraph_adj_eq_germ {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (H : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k)) (U : Ultrafilter ℕ)
    (a : (U : Filter ℕ).Product V) :
    nonstdCardGraph H U
        (Relations.formula₂ adj (Term.var (.inl (0 : Fin 1))) (Term.var (.inr (0 : Fin 1)))) ![a] =
      toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (d k : ℤ)) := by
  obtain ⟨a₀, ha⟩ := exists_cast_rep_singleton U a
  rw [ha, nonstdCardGraph_cast, toFilterGerm_eq_iff]
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  refine Eventually.of_forall fun k ↦ ?_
  have htuple : (fun _ : Fin 1 ↦ a₀ k) = ![a₀ k] := by ext r; fin_cases r; rfl
  dsimp only
  rw [htuple, fiberCard_adj_eq_degree (H k) (a₀ k), hreg k (a₀ k)]

/-- In any forest ultraproduct, the neighborhood `x R a` of every vertex `a` has nonstandard
cardinality `evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 1)` (`\beta`). -/
theorem nonstdCardGraph_adj_eq_evalNonstdPoly {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U)
    (a : (U : Filter ℕ).Product V) :
    nonstdCardGraph H U
        (Relations.formula₂ adj (Term.var (.inl (0 : Fin 1))) (Term.var (.inr (0 : Fin 1)))) ![a] =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 1) := by
  rw [nonstdCardGraph_adj_eq_germ H (isForestUltraproduct_iff.mp hF).2.1 U a,
    evalNonstdPoly_eq_germ]
  simp

/-- In any ultraproduct of `d(k)`-regular finite graphs, the unit sphere `D_1(x, a)` in `distLang`
around every vertex `a` has nonstandard cardinality `[d(k)]_U`. -/
theorem nonstdCardDist_one_eq_germ {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (H : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k)) (U : Ultrafilter ℕ)
    (a : (U : Filter ℕ).Product V) :
    nonstdCardDist H U
        (distAtomFormula 1 (Term.var (.inl (0 : Fin 1))) (Term.var (.inr (0 : Fin 1)))) ![a] =
      toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (d k : ℤ)) := by
  obtain ⟨a₀, ha⟩ := exists_cast_rep_singleton U a
  rw [ha, nonstdCardDist_cast, toFilterGerm_eq_iff]
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  refine Eventually.of_forall fun k ↦ ?_
  have htuple : (fun _ : Fin 1 ↦ a₀ k) = ![a₀ k] := by ext r; fin_cases r; rfl
  dsimp only
  rw [htuple, fiberCard_distAtomFormula_one_eq_degree (H k) (a₀ k), hreg k (a₀ k)]

/-- In any forest ultraproduct, the unit sphere `D_1(x, a)` in `distLang` around every vertex `a`
has nonstandard cardinality
`evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 1)` (`\beta`). -/
theorem nonstdCardDist_one_eq_evalNonstdPoly {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U)
    (a : (U : Filter ℕ).Product V) :
    nonstdCardDist H U
        (distAtomFormula 1 (Term.var (.inl (0 : Fin 1))) (Term.var (.inr (0 : Fin 1)))) ![a] =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 1) := by
  rw [nonstdCardDist_one_eq_germ H (isForestUltraproduct_iff.mp hF).2.1 U a,
    evalNonstdPoly_eq_germ]
  simp

/-! ## Algebraic Independence of $\alpha$ and $\beta$ over $\mathbb{Z}$ -/

private lemma monomialPairDeg_eq (s : Fin 2 →₀ ℕ) :
    monomialPairDeg s = toLex (s 0, s 1) :=
  congrArg toLex (ofLex_monomialPairDeg s)

private lemma mem_support_leadingExpLex {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) :
    leadingExpLex p ∈ p.support := by
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup' hsupp monomialPairDeg
  have hpair : leadingPairDeg p = (s 0, s 1) := by
    rw [leadingPairDeg_def]
    split_ifs
    rw [hmax, ofLex_monomialPairDeg]
  have hexp : leadingExpLex p = s := by
    ext i
    fin_cases i
    · change leadingExpLex p 0 = s 0
      rw [leadingExpLex_zero, hpair]
    · change leadingExpLex p 1 = s 1
      rw [leadingExpLex_one, hpair]
  rwa [hexp]

private lemma lt_leadingExpLex_of_mem_support_of_ne {p : MvPolynomial (Fin 2) ℤ}
    {s : Fin 2 →₀ ℕ} (hs : s ∈ p.support) (hne : s ≠ leadingExpLex p) :
    s 0 < leadingExpLex p 0 ∨ (s 0 = leadingExpLex p 0 ∧ s 1 < leadingExpLex p 1) := by
  have hsupp : p.support.Nonempty := ⟨s, hs⟩
  have hpair : toLex (leadingExpLex p 0, leadingExpLex p 1) =
      p.support.sup' hsupp monomialPairDeg := by
    rw [leadingExpLex_zero, leadingExpLex_one, leadingPairDeg_def]
    split_ifs
    rfl
  have hle : monomialPairDeg s ≤ monomialPairDeg (leadingExpLex p) := by
    rw [monomialPairDeg_eq (leadingExpLex p), hpair]
    exact Finset.le_sup' monomialPairDeg hs
  have hlt : monomialPairDeg s < monomialPairDeg (leadingExpLex p) :=
    lt_of_le_of_ne hle (monomialPairDeg_injective.ne hne)
  rw [monomialPairDeg_eq, monomialPairDeg_eq, Prod.Lex.lt_iff] at hlt
  exact hlt

private lemma coeff_zero_poly (s : Fin 2 →₀ ℕ) :
    (0 : MvPolynomial (Fin 2) ℤ).coeff s = 0 := by
  refine MvPolynomial.notMem_support_iff.mp ?_
  rw [MvPolynomial.support_zero]
  exact Finset.notMem_empty s

private lemma coeff_neg_poly (p : MvPolynomial (Fin 2) ℤ) (s : Fin 2 →₀ ℕ) :
    (-p).coeff s = -p.coeff s :=
  map_neg (MvPolynomial.lcoeff ℤ s) p

private lemma support_neg_poly (p : MvPolynomial (Fin 2) ℤ) :
    (-p).support = p.support := by
  ext s
  simp only [MvPolynomial.mem_support_iff, coeff_neg_poly, neg_ne_zero]

private lemma leadingCoeffLex_zero_eq : leadingCoeffLex 0 = 0 := by
  rw [leadingCoeffLex_def, coeff_zero_poly]

private lemma leadingCoeffLex_ne_zero_of_ne_zero {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) :
    leadingCoeffLex p ≠ 0 := by
  rw [leadingCoeffLex_def]
  exact MvPolynomial.mem_support_iff.mp (mem_support_leadingExpLex hp)

private lemma leadingCoeffLex_neg (p : MvPolynomial (Fin 2) ℤ) :
    leadingCoeffLex (-p) = -leadingCoeffLex p := by
  have hpair : leadingPairDeg (-p) = leadingPairDeg p := by
    rw [leadingPairDeg_def, leadingPairDeg_def, support_neg_poly]
  have hexp : leadingExpLex (-p) = leadingExpLex p := by
    ext i
    fin_cases i
    · change leadingExpLex (-p) 0 = leadingExpLex p 0
      rw [leadingExpLex_zero, leadingExpLex_zero, hpair]
    · change leadingExpLex (-p) 1 = leadingExpLex p 1
      rw [leadingExpLex_one, leadingExpLex_one, hpair]
  rw [leadingCoeffLex_def, leadingCoeffLex_def, hexp, coeff_neg_poly]

private lemma eval_bivariate_eq_sum (X Y : ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval ![X, Y] p =
      ∑ s ∈ p.support, p.coeff s * (X ^ (s 0) * Y ^ (s 1)) := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod : (∏ i ∈ s.support, (![X, Y] i) ^ (s i)) = ∏ i : Fin 2, (![X, Y] i) ^ (s i) :=
    Finset.prod_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma sum_term_ge_neg_sum_natAbs (S : Finset (Fin 2 →₀ ℕ)) (p : MvPolynomial (Fin 2) ℤ)
    (X Y B : ℤ)
    (hbound : ∀ s ∈ S, 0 ≤ X ^ (s 0) * Y ^ (s 1) ∧ X ^ (s 0) * Y ^ (s 1) ≤ B) :
    -((∑ s ∈ S, (p.coeff s).natAbs : ℕ) : ℤ) * B ≤
      ∑ s ∈ S, p.coeff s * (X ^ (s 0) * Y ^ (s 1)) := by
  have hsum_eq : -((∑ s ∈ S, (p.coeff s).natAbs : ℕ) : ℤ) * B =
      ∑ s ∈ S, (-((p.coeff s).natAbs : ℤ) * B) := by
    rw [Nat.cast_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    ext s
    ring
  rw [hsum_eq]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hnonneg, hle⟩ := hbound s hs
  have habs : -((p.coeff s).natAbs : ℤ) ≤ p.coeff s := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le (p.coeff s)
  have h1 : -((p.coeff s).natAbs : ℤ) * B ≤ -((p.coeff s).natAbs : ℤ) * (X ^ (s 0) * Y ^ (s 1)) :=
    mul_le_mul_of_nonpos_left hle (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))
  have h2 : -((p.coeff s).natAbs : ℤ) * (X ^ (s 0) * Y ^ (s 1)) ≤
      p.coeff s * (X ^ (s 0) * Y ^ (s 1)) :=
    mul_le_mul_of_nonneg_right habs hnonneg
  linarith

/-- **Moore-dominance positivity theorem**: Along any forest ultraproduct
`IsForestUltraproduct H d U`, every bivariate polynomial `p ∈ ℤ[t₁, t₂]` with
`0 < leadingCoeffLex p` eventually evaluates to at least `1` at `(|V k|, d k)`. -/
theorem eventually_eval_pos_of_leadingCoeffLex_pos {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U)
    {p : MvPolynomial (Fin 2) ℤ} (hp_pos : 0 < leadingCoeffLex p) :
    ∀ᶠ k in (U : Filter ℕ), 1 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] p := by
  obtain ⟨hne, hreg, _, hd, hg⟩ := isForestUltraproduct_iff.mp hF
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    rw [h0, leadingCoeffLex_zero_eq] at hp_pos
    omega
  let s₀ := leadingExpLex p
  have hs₀ : s₀ ∈ p.support := mem_support_leadingExpLex hp_ne
  let m₀ : ℕ := s₀ 0
  let n₀ : ℕ := s₀ 1
  let A : ℤ := p.coeff s₀
  have hA : 1 ≤ A := by
    change 1 ≤ p.coeff (leadingExpLex p)
    rw [← leadingCoeffLex_def]
    omega
  let R := p.support.erase s₀
  let S₁ := R.filter (fun s ↦ s 0 = m₀)
  let S₂ := R.filter (fun s ↦ ¬ s 0 = m₀)
  let C : ℕ := ∑ s ∈ R, (p.coeff s).natAbs
  let D₂ : ℕ := p.support.sup (fun s ↦ s 1)
  refine ((hd (C + 3)).and (hg (2 * (2 * D₂ + 1) + 1))).mono fun k ⟨hk_d, hk_g⟩ ↦ ?_
  let _ : Nonempty (V k) := hne k
  have hmoore_nat : (C + 2) * (d k) ^ D₂ ≤ Fintype.card (V k) := by
    have hm := pow_sub_one_le_card_of_isRegularOfDegree_egirth (hreg k) hk_g
    have hsq : d k ≤ (d k - 1) ^ 2 := by
      obtain ⟨u, hu⟩ : ∃ u : ℕ, d k = u + 3 := ⟨d k - 3, by omega⟩
      rw [hu]
      change u + 3 ≤ (u + 2) ^ 2
      nlinarith
    have hpow : (C + 2) * (d k) ^ D₂ ≤ (d k - 1) ^ (2 * D₂ + 1) := by
      rw [pow_add, pow_one, mul_comm _ (d k - 1), pow_mul]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hsq D₂)
    exact hpow.trans hm
  let X : ℤ := (Fintype.card (V k) : ℤ)
  let Y : ℤ := (d k : ℤ)
  have hY_ge : (C : ℤ) + 3 ≤ Y := by
    have hcast : ((C + 3 : ℕ) : ℤ) ≤ (d k : ℤ) := Int.ofNat_le.mpr hk_d
    push_cast at hcast
    exact hcast
  have hY1 : (1 : ℤ) ≤ Y := by linarith
  have hX_moore : ((C : ℤ) + 2) * Y ^ D₂ ≤ X := by
    have hcast : (((C + 2) * (d k) ^ D₂ : ℕ) : ℤ) ≤ (Fintype.card (V k) : ℤ) :=
      Int.ofNat_le.mpr hmoore_nat
    push_cast at hcast
    exact hcast
  have hYD2_ge : (1 : ℤ) ≤ Y ^ D₂ := one_le_pow₀ hY1
  have hX1 : (1 : ℤ) ≤ X := by nlinarith
  have hdecomp : MvPolynomial.eval ![X, Y] p =
      A * (X ^ m₀ * Y ^ n₀) +
        (∑ s ∈ S₁, p.coeff s * (X ^ (s 0) * Y ^ (s 1))) +
        (∑ s ∈ S₂, p.coeff s * (X ^ (s 0) * Y ^ (s 1))) := by
    rw [eval_bivariate_eq_sum, ← Finset.insert_erase hs₀,
      Finset.sum_insert (Finset.notMem_erase s₀ p.support)]
    have hsplit : ∑ x ∈ R, p.coeff x * (X ^ x 0 * Y ^ x 1) =
        (∑ s ∈ S₁, p.coeff s * (X ^ s 0 * Y ^ s 1)) +
          (∑ s ∈ S₂, p.coeff s * (X ^ s 0 * Y ^ s 1)) := by
      dsimp only [S₁, S₂]
      rw [← Finset.sum_union (Finset.disjoint_filter_filter_not R R (fun s ↦ s 0 = m₀)),
        Finset.filter_union_filter_not_eq (fun s ↦ s 0 = m₀) R]
    change A * (X ^ m₀ * Y ^ n₀) + ∑ x ∈ R, p.coeff x * (X ^ x 0 * Y ^ x 1) = _
    rw [hsplit, add_assoc]
  have hS1_dom : X ^ m₀ ≤
      A * (X ^ m₀ * Y ^ n₀) + ∑ s ∈ S₁, p.coeff s * (X ^ (s 0) * Y ^ (s 1)) := by
    cases hn₀ : n₀ with
    | zero =>
      have hS1_empty : S₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        obtain ⟨hsR, hs0⟩ := Finset.mem_filter.mp hs
        have hlt := lt_leadingExpLex_of_mem_support_of_ne (Finset.mem_of_mem_erase hsR)
          (Finset.ne_of_mem_erase hsR)
        rcases hlt with hlt0 | ⟨_, hlt1⟩
        · exact absurd hs0 hlt0.ne
        · change s 1 < n₀ at hlt1
          omega
      rw [hS1_empty, Finset.sum_empty, add_zero, pow_zero, mul_one]
      have hXm0_nonneg : (0 : ℤ) ≤ X ^ m₀ := pow_nonneg (by linarith) m₀
      nlinarith
    | succ n' =>
      have hB1_nonneg : (0 : ℤ) ≤ X ^ m₀ * Y ^ n' := by positivity
      have hS1_lb := sum_term_ge_neg_sum_natAbs S₁ p X Y (X ^ m₀ * Y ^ n')
        fun s hs ↦ by
          obtain ⟨hsR, hs0⟩ := Finset.mem_filter.mp hs
          have hlt := lt_leadingExpLex_of_mem_support_of_ne (Finset.mem_of_mem_erase hsR)
            (Finset.ne_of_mem_erase hsR)
          have hs1_le : s 1 ≤ n' := by
            rcases hlt with hlt0 | ⟨_, hlt1⟩
            · exact absurd hs0 hlt0.ne
            · change s 1 < n₀ at hlt1
              omega
          refine ⟨by positivity, ?_⟩
          rw [hs0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 hs1_le) (by positivity)
      have hC1_le : (∑ s ∈ S₁, (p.coeff s).natAbs) ≤ C :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ R)
      have hC1_int : ((∑ s ∈ S₁, (p.coeff s).natAbs : ℕ) : ℤ) ≤ (C : ℤ) := by
        exact_mod_cast hC1_le
      have hYn' : (1 : ℤ) ≤ Y ^ n' := one_le_pow₀ hY1
      have hlead : ((C : ℤ) + 1) * (X ^ m₀ * Y ^ n') ≤ A * (X ^ m₀ * Y ^ (n' + 1)) := by
        calc ((C : ℤ) + 1) * (X ^ m₀ * Y ^ n')
            ≤ Y * (X ^ m₀ * Y ^ n') := mul_le_mul_of_nonneg_right (by linarith) hB1_nonneg
          _ = 1 * (X ^ m₀ * Y ^ (n' + 1)) := by rw [pow_succ]; ring
          _ ≤ A * (X ^ m₀ * Y ^ (n' + 1)) := mul_le_mul_of_nonneg_right hA (by positivity)
      have hXm0_le : X ^ m₀ ≤ X ^ m₀ * Y ^ n' :=
        le_mul_of_one_le_right (by positivity) hYn'
      nlinarith
  cases hm₀ : m₀ with
  | zero =>
    have hS2_empty : S₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨hsR, hs0_ne⟩ := Finset.mem_filter.mp hs
      have hlt := lt_leadingExpLex_of_mem_support_of_ne (Finset.mem_of_mem_erase hsR)
        (Finset.ne_of_mem_erase hsR)
      rcases hlt with hlt0 | ⟨hs0_eq, _⟩
      · change s 0 < m₀ at hlt0
        omega
      · exact hs0_ne hs0_eq
    rw [hm₀] at hdecomp hS1_dom
    rw [hdecomp, hS2_empty, Finset.sum_empty, add_zero]
    simpa using hS1_dom
  | succ m' =>
    have hS2_lb := sum_term_ge_neg_sum_natAbs S₂ p X Y (X ^ m' * Y ^ D₂)
      fun s hs ↦ by
        obtain ⟨hsR, hs0_ne⟩ := Finset.mem_filter.mp hs
        have hs_supp : s ∈ p.support := Finset.mem_of_mem_erase hsR
        have hlt := lt_leadingExpLex_of_mem_support_of_ne hs_supp (Finset.ne_of_mem_erase hsR)
        have hs0_le : s 0 ≤ m' := by
          rcases hlt with hlt0 | ⟨hs0_eq, _⟩
          · change s 0 < m₀ at hlt0
            omega
          · exact absurd hs0_eq hs0_ne
        have hs1_le : s 1 ≤ D₂ := Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t 1) hs_supp
        refine ⟨by positivity, ?_⟩
        exact mul_le_mul (pow_le_pow_right₀ hX1 hs0_le) (pow_le_pow_right₀ hY1 hs1_le)
          (by positivity) (by positivity)
    have hC2_le : (∑ s ∈ S₂, (p.coeff s).natAbs) ≤ C :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ R)
    have hC2_int : ((∑ s ∈ S₂, (p.coeff s).natAbs : ℕ) : ℤ) ≤ (C : ℤ) := by
      exact_mod_cast hC2_le
    have hXm' : (1 : ℤ) ≤ X ^ m' := one_le_pow₀ hX1
    have hX_step : (C : ℤ) * (X ^ m' * Y ^ D₂) + X ^ m' ≤ X ^ (m' + 1) := by
      calc (C : ℤ) * (X ^ m' * Y ^ D₂) + X ^ m'
          = ((C : ℤ) * Y ^ D₂ + 1) * X ^ m' := by ring
        _ ≤ (((C : ℤ) + 2) * Y ^ D₂) * X ^ m' :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ X * X ^ m' := mul_le_mul_of_nonneg_right hX_moore (by positivity)
        _ = X ^ (m' + 1) := by rw [pow_succ']
    have hB2_nonneg : (0 : ℤ) ≤ X ^ m' * Y ^ D₂ := by positivity
    rw [hm₀] at hdecomp hS1_dom
    change 1 ≤ MvPolynomial.eval ![X, Y] p
    nlinarith

/-- If a nonzero polynomial `p ∈ ℤ[t₁, t₂]` is eventually nonnegative along a forest ultraproduct,
then its lexicographic leading coefficient `leadingCoeffLex p` is strictly positive. -/
theorem leadingCoeffLex_pos_of_eventually_nonneg {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U)
    {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0)
    (hnonneg : ∀ᶠ k in (U : Filter ℕ),
      0 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] p) :
    0 < leadingCoeffLex p := by
  have hne : leadingCoeffLex p ≠ 0 := leadingCoeffLex_ne_zero_of_ne_zero hp
  by_contra hnot_pos
  have hneg_pos : 0 < leadingCoeffLex (-p) := by
    rw [leadingCoeffLex_neg]
    omega
  have hev := eventually_eval_pos_of_leadingCoeffLex_pos hF hneg_pos
  obtain ⟨k, hk_neg, hk_nonneg⟩ := (hev.and hnonneg).exists
  rw [map_neg] at hk_neg
  omega

private lemma zero_germ_eq (U : Ultrafilter ℕ) :
    (0 : Filter.Germ (U : Filter ℕ) ℤ) = toFilterGerm (U : Filter ℕ) (fun _ ↦ 0) := by
  rw [toFilterGerm_def]
  rfl

/-- Evaluation of a constant polynomial `C c` at `(α, β)`. -/
theorem evalNonstdPoly_C (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) (c : ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.C c) =
      (c : Filter.Germ (U : Filter ℕ) ℤ) := by
  rw [evalNonstdPoly_eq_germ]
  simp only [MvPolynomial.eval_C, toFilterGerm_def]
  rfl

/-- Evaluation of an integer-cast polynomial `(c : MvPolynomial (Fin 2) ℤ)` at `(α, β)`. -/
@[simp]
theorem evalNonstdPoly_intCast (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) (c : ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (c : MvPolynomial (Fin 2) ℤ) =
      (c : Filter.Germ (U : Filter ℕ) ℤ) := by
  rw [evalNonstdPoly_eq_germ]
  simp only [map_intCast, toFilterGerm_def]
  rfl

/-- Evaluation of `0` at `(α, β)` is `0`. -/
@[simp]
theorem evalNonstdPoly_zero (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) 0 = 0 := by
  simpa using evalNonstdPoly_C V d U 0

/-- Evaluation of `p + q` at `(α, β)` splits additively. -/
@[simp]
theorem evalNonstdPoly_add (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) (p q : MvPolynomial (Fin 2) ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p + q) =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p +
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) q := by
  simp only [evalNonstdPoly_eq_germ, map_add, toFilterGerm_def]
  rfl

/-- Evaluation of `-p` at `(α, β)` negates evaluation. -/
@[simp]
theorem evalNonstdPoly_neg (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (-p) =
      -evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  simp only [evalNonstdPoly_eq_germ, map_neg, toFilterGerm_def]
  rfl

/-- Evaluation of `p - q` at `(α, β)` splits over subtraction. -/
@[simp]
theorem evalNonstdPoly_sub (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) (p q : MvPolynomial (Fin 2) ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p - q) =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p -
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) q := by
  simp only [evalNonstdPoly_eq_germ, map_sub, toFilterGerm_def]
  rfl

/-- Evaluation of `p * q` at `(α, β)` splits multiplicatively. -/
@[simp]
theorem evalNonstdPoly_mul (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) (p q : MvPolynomial (Fin 2) ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p * q) =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p *
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) q := by
  simp only [evalNonstdPoly_eq_germ, map_mul, toFilterGerm_def]
  rfl

/-- Along any forest ultraproduct, `p(α, β) = 0` in `ℤ^U` if and only if `p = 0` in `ℤ[t₁, t₂]`. -/
theorem evalNonstdPoly_eq_zero_iff {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U)
    (p : MvPolynomial (Fin 2) ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p = 0 ↔ p = 0 := by
  constructor
  · intro heq
    by_contra hp
    rw [evalNonstdPoly_eq_germ, zero_germ_eq U, toFilterGerm_eq_iff] at heq
    have hnonneg : ∀ᶠ k in (U : Filter ℕ),
        0 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] p :=
      heq.mono fun k hk ↦ by dsimp only at hk; omega
    have hpos := leadingCoeffLex_pos_of_eventually_nonneg hF hp hnonneg
    have hev1 := eventually_eval_pos_of_leadingCoeffLex_pos hF hpos
    obtain ⟨k, hk0, hk1⟩ := (heq.and hev1).exists
    dsimp only at hk0
    omega
  · rintro rfl
    exact evalNonstdPoly_zero V d U

/-- **Algebraic independence of $\alpha$ and $\beta$ over $\mathbb{Z}$**: Along any forest
ultraproduct, polynomial evaluation `evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U)` is
injective on `MvPolynomial (Fin 2) ℤ`. -/
theorem evalNonstdPoly_injective {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    Function.Injective (evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U)) := by
  intro p q hpq
  have hsub : evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p - q) = 0 := by
    rw [evalNonstdPoly_sub, hpq, sub_self]
  exact sub_eq_zero.mp ((evalNonstdPoly_eq_zero_iff hF (p - q)).mp hsub)

end Papers.arxiv_2309_00991
